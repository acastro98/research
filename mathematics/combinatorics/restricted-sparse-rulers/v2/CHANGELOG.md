# Changes since the first edition

[First edition on Hexagon](https://hexagonmath.org/2612.03517v1) · [Second-edition PDF](restricted-sparse-rulers-v2.pdf) · [Reproduction instructions](README.md)

The lower endpoint for the squared cost increases from 2.4361 to 1949/800 = 2.43625. Section 2 shows why changing only the threshold in the previous computation fails. A probability law allowed by the relaxation violates a bound for one of the former disks. Whether that law comes from actual marks is immaterial to this test.

Sections 3 and 4 introduce a logarithmic coordinate for the displacement of a Fourier zero and allow the same distribution of excess distances to determine both the predicted motions and coefficients of a separating inequality. The coefficients are fixed before the mark varies. Section 5 accounts for rounding, the entire range of marks and distances and every choice of vanishing factors. A new certificate covers 182 closed rectangles. Use the corresponding programs and data together.

Section 6 proves both the finite bound and a strict uniform bound. Section 7 retains the earlier supported comparison and its dependence on a transfer theorem. The resulting open interval for the squared limit has width 0.000526637802093. The limit itself remains undetermined. Section 8 describes the checks and the numerical premise that remains external to Lean.
