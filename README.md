# Making a polygon regular by moving one vertex at a time

## Original statement

For every labelled configuration of at least three planar points, finitely many vertex-centroid moves can make it a regular polygon exactly when the points are noncollinear if a vertex at the centroid must stay put during its move. If that vertex can depart in any direction, every configuration can be made regular.

## Source or original work

Steve Gray posed the question in 2003. Joseph O’Rourke and Gray edited the entry in 2005. Yongjie Guan gives a written solution for both rules at coincidence in Corollary 2 of the third version of his paper.

## Definitions and assumptions

Keep the labels in cyclic order. Points may repeat and edges may cross. One step leaves all other points fixed and moves the chosen vertex anywhere along the whole line through it and the current arithmetic mean of all vertices. At coincidence use the stated convention. There are no restrictions during motion. The target has positive radius and successive labels advance by one equal angular step in either orientation.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Transforming Polygons via Vertex-Centroid Moves

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000060

File SHA-256: de6c9393805a731038c2c9741f842c07c0da5f3eead719076bd38199c377426b

Problem 60, Statement and Status/Conjectures

Given an arbitrary polygon, transform it by a finite sequence of
``vertex-centroid'' moves to a regular polygon.
A \emph{vertex-centroid move} is a translation of
a vertex $v$ along the line $vm$, where $m$ is the
centroid of the vertices of the polygon, i.e.,
$1/n$-th of the sum of the vertex coordinates.
Vertices may move only one at a time, but in any
order and any number of times.
