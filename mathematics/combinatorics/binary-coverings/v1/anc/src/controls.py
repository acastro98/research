"""Positive and negative controls for each row parser, with a complete toy design."""
from pathlib import Path
import subprocess


def syntax(command, work):
    toy = work / '4.3.2.txt'
    suffix = '\n1 2 4\n2 3 4\n'
    cases = ['1 2 3 ' + '9'*40, '1 2 3 ' + '9'*40 + ' ', '1 2 3 4', '1 2 3 x', '1 2 3x',
             '1 2', '1 2 2', '1 2 +3', '1 2 -3', '1 2 0', '1 2 5', '1 2 4',
             '1 2 3_0', '1 2 3\n', '1 2 3' + chr(0) + 'x']
    for i, first in enumerate(['1 2 3', *cases]):
        toy.write_text(first + suffix, encoding='ascii')
        r = subprocess.run([*command, toy], capture_output=True, text=True)
        if i == 0:
            if r.returncode or '0 missed' not in r.stdout and '0 uncovered' not in r.stdout:
                raise RuntimeError(f'Valid toy rejected by {command} {r.stderr}')
        else:
            if r.returncode <= 0 or not any(msg in r.stderr for msg in
                   ('Bad label', 'Invalid or repeated', 'Invalid row', 'Malformed or repeated')):
                raise RuntimeError(f'{command} did not reject row {i} for a syntax error: {r.stderr}')
    print(f'{len(cases)} malformed inputs rejected by {Path(command[-1]).name}.',
          flush=True)
