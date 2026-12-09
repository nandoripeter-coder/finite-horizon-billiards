"""Crystal-structure starting tables for fb_latslp (any lattice): basis columns, centres in lattice coordinates,
radii from touching / hole-filling geometry; everything rescaled to det B = 1.

    python3 code/zoo_starts.py      -> results/fewballs/zoo-<name>.json
"""
import json
import numpy as np

S3 = np.sqrt(3.0)
C_HCP = np.sqrt(8 / 3)
HEX = np.array([[1, 0, 0], [-0.5, S3 / 2, 0], [0, 0, C_HCP]]).T          # columns a1, a2, c (a = 1)
FCC = np.array([[0, 1, 1], [1, 0, 1], [1, 1, 0]], float).T / 2           # a = 1, nn distance 1/sqrt2
BCC = np.array([[-1, 1, 1], [1, -1, 1], [1, 1, -1]], float).T / 2
SC = np.eye(3)

R_OCT = (np.sqrt(2) - 1) / 2            # octahedral hole radius for touching balls of radius 1/2
R_TET = (np.sqrt(1.5) - 1) / 2          # tetrahedral hole radius
u = 3 / 8

Z = {}
# hexagonal family (big balls touch: radius 1/2)
Z["nias-m4"] = (HEX, [[1/3, 2/3, 1/4], [2/3, 1/3, 3/4], [0, 0, 0], [0, 0, 1/2]], [.5, .5, R_OCT, R_OCT])
Z["cdi2-m3"] = (HEX, [[1/3, 2/3, 1/4], [2/3, 1/3, 3/4], [0, 0, 0]], [.5, .5, R_OCT])
Z["wurtzite-m4"] = (HEX, [[1/3, 2/3, 0], [2/3, 1/3, 1/2], [1/3, 2/3, u], [2/3, 1/3, 1/2 + u]],
                    [.5, .5, R_TET, R_TET])
Z["hcp-oct-tet-m4"] = (HEX, [[1/3, 2/3, 1/4], [2/3, 1/3, 3/4], [0, 0, 0], [1/3, 2/3, 1/4 + u]],
                       [.5, .5, R_OCT, R_TET])
Z["lonsdaleite-eq-m4"] = (HEX, [[1/3, 2/3, 0], [2/3, 1/3, 1/2], [1/3, 2/3, u], [2/3, 1/3, 1/2 + u]],
                          [u * C_HCP / 2] * 4)
# cubic family on the simple cubic lattice (a = 1)
Z["perovskite-AB2X-m4"] = (SC, [[0, 0, 0], [.5, .5, .5], [.5, .5, 0], [.5, 0, .5]], [.354, .146, .146, .146])
Z["perovskite-ABX2-m4"] = (SC, [[0, 0, 0], [.5, .5, .5], [.5, .5, 0], [0, .5, .5]], [.354, .146, .146, .146])
Z["cscl-2face-m4"] = (SC, [[0, 0, 0], [.5, .5, .5], [.5, .5, 0], [0, .5, .5]], [.45, .4, .1, .1])
# FCC family
Z["zincblende-oct-m3"] = (FCC, [[0, 0, 0], [.25, .25, .25], [.5, .5, .5]],
                          [np.sqrt(2) / 4, (np.sqrt(3) / 4 - np.sqrt(2) / 4), .5 - np.sqrt(2) / 4])
Z["spinel-like-m4"] = (FCC, [[0, 0, 0], [.5, .5, .5], [.25, .25, .25], [.5, 0, 0]],
                       [np.sqrt(2) / 4, .5 - np.sqrt(2) / 4, np.sqrt(3) / 4 - np.sqrt(2) / 4, .1])
# BCC family
Z["bcc-tet-m3"] = (BCC, [[0, 0, 0], [.5, .25, .75], [.25, .75, .5]], [S3 / 4, .126, .126])
# equal-radius m = 6 (Q4)
Z["nias-eq-hcp2-m6"] = (np.array([[1, 0, 0], [-0.5, S3 / 2, 0], [0, 0, 2 * C_HCP]]).T,
                        [[1/3, 2/3, 1/8], [2/3, 1/3, 3/8], [1/3, 2/3, 5/8], [2/3, 1/3, 7/8], [0, 0, 0], [0, 0, .5]],
                        [.3] * 6)
Z["perovskite-eq-m5"] = (SC, [[0, 0, 0], [.5, .5, .5], [.5, .5, 0], [.5, 0, .5], [0, .5, .5]], [.25] * 5)

for name, (B, C, r) in Z.items():
    B = np.asarray(B, float)
    s = abs(np.linalg.det(B)) ** (-1 / 3)
    json.dump(dict(name=f"zoo start {name} (det 1)", basis_columns=(B * s).tolist(), centres_lattice=C,
                   radii=[float(x) * s for x in r]), open(f"results/fewballs/zoo-{name}.json", "w"), indent=1)
    print(name, len(r))
