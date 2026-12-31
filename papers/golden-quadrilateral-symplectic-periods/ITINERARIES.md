# Chart itineraries for the golden quadrilateral

This supplement to [Lemma 1](paper.pdf#page=2) gives the ordered edge pairs for each seed in the paper. Chart `ij` means that the two phase points lie on edges i and j, with local coordinates s and t. Time zero is the first entry. The entry after the last is `01`. Each list describes the first setwise cycle of m rectangles. Repeat that list until step n to recover the pointwise return.

Use φ = (1 + √5)/2 and the paper’s abbreviations a = 2 − φ, b = φ − 1, c = 2φ − 3, d = 5 − 3φ and e = 5φ − 8. The four rightmost columns identify the original faces. Each cell gives a time h and the coordinate that reaches a polygon vertex in the chart at index h modulo m. For example, 5 (t = 0) means that after five steps the second coordinate is zero. These are witnesses along the affine continuation from the interior. Individual boundary points can become singular sooner.

| Seed in chart 01 | m | n | Lower s | Upper s | Lower t | Upper t |
|---|---:|---:|---|---|---|---|
| (0,a) × (a,b) | 3 | 12 | 0 (s = 0) | 5 (t = 0) | 8 (t = 0) | 2 (t = 0) |
| (a,1) × (c,a) | 9 | 36 | 5 (t = 1) | 0 (s = 1) | 14 (t = 1) | 6 (t = 0) |
| (0,d) × (e,d) | 39 | 156 | 0 (s = 0) | 57 (t = 0) | 96 (t = 0) | 18 (t = 0) |
| (0,d) × (0,e) | 98 | 196 | 0 (s = 0) | 57 (t = 0) | 0 (t = 0) | 96 (t = 1) |
| (d,a) × (0,e) | 59 | 236 | 57 (t = 1) | 5 (t = 0) | 0 (t = 0) | 116 (t = 1) |

To check the list, read two successive entries as `ij` and `jk`. Apply equation (1) with these three edge indices to the endpoints of the first interval and move the second interval into first place. Keep the two endpoint labels in their original order when the affine map reverses them. Sort only for comparing rectangles as sets. At a row break the number at the left gives the index of the first pair on that row.

## 3 rectangles, pointwise return at 12

~~~text
 0  01 12 20
~~~

## 9 rectangles, pointwise return at 36

~~~text
 0  01 12 20 01 12 23 31 12 20
~~~

## 39 rectangles, pointwise return at 156

~~~text
 0  01 12 20 01 12 20 01 12 23 30
10  01 12 20 01 12 23 31 12 20 01
20  12 20 01 12 20 01 12 23 30 01
30  12 20 01 12 23 31 12 23 30
~~~

## 98 rectangles, pointwise return at 196

~~~text
 0  01 12 20 01 12 20 01 12 23 30
10  01 12 20 01 12 23 31 12 20 01
20  12 20 01 12 20 01 12 23 30 01
30  12 20 01 12 23 31 12 23 30 01
40  12 20 01 12 20 01 12 23 30 01
50  12 20 01 12 23 31 12 20 01 12
60  20 01 12 20 01 12 23 30 01 12
70  20 01 12 23 31 12 23 30 01 12
80  20 01 12 20 01 12 23 30 01 12
90  20 01 12 23 31 12 23 30
~~~

## 59 rectangles, pointwise return at 236

~~~text
 0  01 12 20 01 12 20 01 12 23 30
10  01 12 20 01 12 23 31 12 20 01
20  12 20 01 12 20 01 12 23 30 01
30  12 20 01 12 23 31 12 23 30 01
40  12 20 01 12 20 01 12 23 30 01
50  12 20 01 12 23 31 12 23 30
~~~

## Cross-checks

The five lists contain 208 rectangles. The counts for charts 01, 12, 20, 23, 30 and 31 are 53, 64, 37, 27, 16 and 11. The projection calculation in [the seed verifier](verify_seeds.py) and the determinant branch table in [the splitting verifier](verify_split.py) give the same branch and endpoint images at every step through each pointwise return.

## Coordinates of the separate rational control

Read [Albers et al., Figure 6](https://arxiv.org/pdf/1912.09404#page=8) in grid units with C at the origin and CE and CB as axes. The four corners are C = (0,0), B = (0,1), A = (1,2) and D = (3,0). The invertible affine map (x,y) ↦ (x,1 + x − y) sends B, A, D, C in that order to (0,0), (1,0), (3,4), (0,1). This is the rational control used by the verifier. The map reverses orientation and preserves parallelism, which determines the next chord. The two orientations give the same periods by reversal.

This control has least periods 9, 10, 20 and 36. The five lists above belong to the irrational table with third vertex (2,2 + √5).
