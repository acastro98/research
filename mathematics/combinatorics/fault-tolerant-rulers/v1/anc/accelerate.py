"""Optional local acceleration of search.py, using only the Python standard
library and a C++17 compiler. The mathematical algorithms are ordinary Python.
This file contains no alternate search implementation. It translates a small
subset of typed Python expressions and statements, plus a stream interface.
Use verify.py --show to inspect the generated translation before compilation.

Domains: counters and Word are unsigned 64-bit, Bits unsigned 128-bit. All
other integers and division numerators fit a signed int. Only floor division
by 2 of a nonnegative even integer occurs. Shift counts are nonnegative and
strictly below the width. The high bits discarded by shifting a candidate
mask are outside the undecided interval. See the accompanying small tests.
"""
import ast
import inspect
import os
from pathlib import Path
import subprocess
import tempfile
import search

if not __debug__:
    raise SystemExit("Require Python assertions")

OPS = {ast.Add: '+', ast.Sub: '-', ast.Mult: '*', ast.FloorDiv: '/',
       ast.LShift: '<<', ast.RShift: '>>', ast.BitAnd: '&', ast.BitOr: '|',
       ast.BitXor: '^', ast.Invert: '~', ast.Not: '!', ast.And: '&&', ast.Or: '||',
       ast.Eq: '==', ast.NotEq: '!=', ast.Lt: '<', ast.LtE: '<=', ast.Gt: '>', ast.GtE: '>='}
KERNELS = (search.bit, search.missing, search.absent, search.scan, search.walk)
ENTRY = ('scan', 'walk')


def expression(x):
    op = lambda operator: OPS[type(operator)]
    f = expression
    if isinstance(x, ast.Name):
        return x.id
    if isinstance(x, ast.Constant) and type(x.value) is int:
        return str(x.value)
    if isinstance(x, ast.Subscript) and f(x.value) == 'counts':
        return 'counts[' + f(x.slice) + ']'
    if isinstance(x, ast.BinOp):
        return '(' + f(x.left) + ' ' + op(x.op) + ' ' + f(x.right) + ')'
    if isinstance(x, ast.UnaryOp):
        return '(' + op(x.op) + f(x.operand) + ')'
    if isinstance(x, ast.Compare) and len(x.ops) == 1:
        return '(' + f(x.left) + ' ' + op(x.ops[0]) + ' ' + f(x.comparators[0]) + ')'
    if isinstance(x, ast.BoolOp):
        return '(' + (' ' + op(x.op) + ' ').join(map(f, x.values)) + ')'
    if isinstance(x, ast.Call) and not x.keywords:
        args = '(' + ', '.join(map(f, x.args)) + ')'
        if isinstance(x.func, ast.Name):
            name = x.func.id
            if name in ('abs', 'min', 'max'):
                return 'std::' + name + args
            if name in ('Bits', 'Word') or name in {g.__name__ for g in KERNELS}:
                return name + args
        elif isinstance(x.func, ast.Attribute):
            a = f(x.func.value)
            attr = x.func.attr
            if a == 'hits' and attr == 'append':
                return 'hits.push_back' + args
            if not x.args:
                lo, hi = 'Word(' + a + ')', 'Word(' + a + ' >> 64)'
                if attr == 'bit_count':
                    return '(__builtin_popcountll(' + lo + ') + __builtin_popcountll(' + hi + '))'
                if attr == 'bit_length':
                    return ('(' + hi + ' ? 128 - __builtin_clzll(' + hi + ') : ' +
                            lo + ' ? 64 - __builtin_clzll(' + lo + ') : 0)')
    raise ValueError(ast.dump(x))


def statements(body, depth=1):
    f = expression
    pad = '    ' * depth
    for s in body:
        if isinstance(s, (ast.If, ast.While)):
            assert not (isinstance(s, ast.While) and s.orelse)
            keyword = 'if' if isinstance(s, ast.If) else 'while'
            test = f(s.test)
            if not isinstance(s.test, (ast.Compare, ast.BoolOp, ast.UnaryOp, ast.BinOp)):
                test = '(' + test + ')'
            yield pad + keyword + ' ' + test + ' {'
            yield from statements(s.body, depth + 1)
            if s.orelse:
                yield pad + '} else {'
                yield from statements(s.orelse, depth + 1)
            yield pad + '}'
            continue
        if isinstance(s, ast.Return):
            line = 'return' if s.value is None else 'return ' + f(s.value)
        elif isinstance(s, ast.Expr):
            line = f(s.value)
        elif isinstance(s, ast.AnnAssign):
            line = f(s.annotation) + ' ' + f(s.target) + ' = ' + f(s.value)
        elif isinstance(s, ast.Assign) and len(s.targets) == 1:
            line = f(s.targets[0]) + ' = ' + f(s.value)
        elif isinstance(s, ast.AugAssign):
            line = f(s.target) + ' ' + OPS[type(s.op)] + '= ' + f(s.value)
        else:
            raise ValueError(ast.dump(s))
        yield pad + line + ';'


def definition(fn):
    tree = ast.parse(inspect.getsource(fn)).body[0]
    assert isinstance(tree, ast.FunctionDef) and not tree.decorator_list
    types = [arg.annotation.id for arg in tree.args.args]
    assert all(t in ('Bits', 'Word', 'int') for t in types)
    params = ', '.join(t + ' ' + a.arg for t, a in zip(types, tree.args.args))
    ret = tree.returns.id if tree.returns else 'void'
    signature = 'static ' + ret + ' ' + tree.name + '(' + params + ')'
    return types, [signature + ' {', *statements(tree.body), '}']


def translation():
    """Generate an inspectable translation unit. One input line per subproblem."""
    lines = ['#include <' + h + '>' for h in ('algorithm', 'cstdint', 'cstdlib', 'iostream', 'vector')]
    lines += ['using Bits = __uint128_t;', 'using Word = std::uint64_t;',
              'static Word counts[' + str(search.SIZE) + '];', 'static std::vector<Bits> hits;']
    params = {}
    for fn in KERNELS:
        params[fn.__name__], definition_lines = definition(fn)
        lines.extend(definition_lines)
    # Stream adapter: unsigned words, least significant half first for Bits.
    lines += ['int main() {', '    int key;', '    while (std::cin >> key) {',
              '        for (auto &x : counts) x = 0;', '        hits.clear();']
    for index, name in enumerate(ENTRY):
        lines.append('        if (key == ' + str(index) + ') {')
        args = []
        for i, t in enumerate(params[name]):
            a = 'p' + str(i)
            lines.append('            Word ' + a + ';')
            lines.append('            if (!(std::cin >> ' + a + ')) return 2;')
            if t == 'Bits':
                lines.append('            Word ' + a + 'hi;')
                lines.append('            if (!(std::cin >> ' + a + 'hi)) return 2;')
                args.append('Bits(' + a + ') | (Bits(' + a + 'hi) << 64)')
            else:
                args.append(t + '(' + a + ')')
        lines += ['            ' + name + '(' + ', '.join(args) + ');', '        }']
    lines += ['        std::cout << hits.size();',
              "        for (Bits x : hits) std::cout << ' ' << Word(x) << ' ' << Word(x >> 64);",
              '        for (int i = 0; i < ' + str(search.SIZE) + '; ++i)',
              "            if (counts[i]) std::cout << ' ' << i << ' ' << counts[i];",
              '        std::cout << std::endl;', '    }', '}']
    return '\n'.join(lines) + '\n'


class Local:
    """Temporary compiler output and a single offline subprocess. No persistent build."""
    def __init__(self, sanitize=False):
        self.sanitize = sanitize

    def __enter__(self):
        self.folder = tempfile.TemporaryDirectory(prefix='ruler-')
        try:
            src = Path(self.folder.name) / 'translated.cpp'
            exe = src.with_suffix('')
            src.write_text(translation(), encoding='ascii')
            flags = ['-std=c++17', '-O3', '-Wall', '-Wextra']
            if self.sanitize:
                flags += ['-fsanitize=undefined', '-fno-sanitize-recover=all']
            subprocess.run([os.environ.get('CXX', 'c++'), *flags, str(src), '-o', str(exe)], check=True)
            self.proc = subprocess.Popen([str(exe)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                         text=True, encoding='ascii')
            return self
        except BaseException:
            self.folder.cleanup()
            raise

    def __exit__(self, typ, val, tb):
        try:
            if typ is not None and self.proc.poll() is None:
                self.proc.terminate()
            self.proc.stdin.close()
            self.proc.stdout.close()
            rc = self.proc.wait()
            if typ is None and rc:
                raise RuntimeError('Local computation failed', rc)
        finally:
            self.folder.cleanup()

    def __call__(self, name, args):
        payload = [ENTRY.index(name)]
        for kind, x in zip(TYPES[name], args, strict=True):
            assert type(x) is int and 0 <= x < (1 << 128)
            if kind == 'Bits':
                payload.extend((x % (1 << 64), x >> 64))
            else:
                assert x < 1 << (31 if kind == 'int' else 64)
                payload.append(x)
        print(*payload, file=self.proc.stdin, flush=True)
        words = list(map(int, self.proc.stdout.readline().split()))
        if not words:
            raise RuntimeError('No result from accelerator')
        end = 1 + 2 * words[0]
        assert 1 <= end <= len(words) and (len(words) - end) % 2 == 0
        hits = [words[i] | (words[i + 1] << 64) for i in range(1, end, 2)]
        stat = dict(zip(words[end::2], words[end + 1::2]))
        assert 2 * len(stat) == len(words) - end
        assert all(0 <= k < search.SIZE and 0 < v < (1 << 64) for k, v in stat.items())
        return stat, hits


TYPES = {name: [arg.annotation.id
                for arg in ast.parse(inspect.getsource(getattr(search, name))).body[0].args.args]
         for name in ENTRY}
