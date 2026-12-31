r"""
Computation of resolutions of singularities.
"""

# Copyright (C) 2026 Boris Zupancic <boris.zupancic@mail.mcgill.ca>
#
# This program is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.
#
# This program is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
# GNU General Public License for more details.
#
# You should have received a copy of the GNU General Public License
# along with this program.  If not, see <https://www.gnu.org/licenses/>.

from __future__ import annotations

from sage.structure.sage_object import SageObject

from .associated_center.associated_center import AssociatedCenter
from .weighted.blowups import WeightedBlowup, strict_transform
from .Orbifolds.morphisms import OrbifoldMorphism


class Resolution(OrbifoldMorphism):
    r"""
    A resolution of singularities of an :class:`OrbifoldSubscheme`.

    Mathematically, a resolution is a proper surjective morphism
    `\phi: Y' \to Y` such that `Y'` is smooth and `\phi` is an
    isomorphism over the smooth locus of `Y`.  The constructor enforces
    these four conditions.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Y = X.subscheme(x^2 + y^3)
        sage: R = resolve(Y)
        sage: R.domain().is_smooth()
        True
        sage: R.codomain() == Y
        True
        sage: R.is_smooth()
        True
        sage: R.is_proper(), R.is_surjective()
        (True, True)
        sage: R.is_isomorphism_outside_singular_locus()
        True
    """

    def __init__(self, domain, codomain_or_morphism, morphism=None):
        if morphism is None:
            morphism = codomain_or_morphism
            codomain = morphism.codomain()
        else:
            codomain = codomain_or_morphism
        if not isinstance(morphism, OrbifoldMorphism):
            raise TypeError("morphism must be an OrbifoldMorphism")
        super().__init__(
            domain,
            codomain,
            chart_maps=morphism.chart_maps,
            proper=morphism.is_proper(),
            surjective=morphism.is_surjective(),
            isomorphism_outside_singular_locus=morphism.is_isomorphism_outside_singular_locus(),
        )
        if not self.is_smooth():
            raise ValueError("the resolution domain must be smooth")
        if not self.is_proper():
            raise ValueError("the resolution morphism must be proper")
        if not self.is_surjective():
            raise ValueError("the resolution morphism must be surjective")
        if not self.is_isomorphism_outside_singular_locus():
            raise ValueError(
                "the resolution morphism must be an isomorphism outside the singular locus"
            )

    def morphism(self):
        r"""Return the resolution morphism itself."""
        return self

    def is_smooth(self):
        r"""Return whether the resolved domain is smooth."""
        return self._domain.is_smooth()

    def singular_locus(self):
        r"""
        Return the singular locus of the original subscheme.

        Not yet implemented in the template class.
        """
        raise NotImplementedError("singular locus computation is not yet implemented")

    def _repr_(self):
        return f"Resolution of {self._codomain} with domain {self._domain}"


def resolve(Y, max_steps: int = 20, track_steps: bool = False):
    r"""
    Compute an embedded resolution by recursively blowing up along the
    associated center and taking strict transforms, as in [ATW2024]_.

    INPUT:

    - ``Y`` -- an algebraic subscheme or an orbifold subscheme.
    - ``max_steps`` -- maximum number of weighted blow-up steps.
    - ``track_steps`` -- boolean (default ``False``); if ``True``, also
      return the chronological tuple of weighted blow-up steps
      ``(B, Z, phi)``.

    OUTPUT:

    - a :class:`Resolution` object storing the smooth resolved domain and
      resolution morphism;
    - if ``track_steps=True``, a pair ``(resolution, steps)``.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *

    Smooth input is returned with its identity morphism::

        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Y = X.subscheme(y^2 - x)
        sage: R = resolve(Y)
        sage: R.domain().is_smooth()
        True
        sage: R.domain() == Y and R.codomain() == Y
        True
        sage: R.is_smooth()
        True
        sage: R, steps = resolve(Y, track_steps=True)
        sage: steps
        ()

    The cusp resolves after one weighted blow-up::

        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Y = X.subscheme(x^2 + y^3)
        sage: R, steps = resolve(Y, track_steps=True)
        sage: Yr = R.domain()
        sage: print(Yr)
        Orbifold subscheme of Orbifold scheme with 2 chart(s) over Affine Space of dimension 2 over Rational Field described in 2 chart(s)
        sage: Yr.is_smooth()
        True
        sage: len(steps)
        1
        sage: sorted(Yr.ambient.smooth_charts())
        [0, 1]

    Starting cusp:

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 2, names=['x', 'y'])
        x, y = X.coordinate_ring().gens()
        Y = X.subscheme(x**2 + y**3)
        p = implicit_plot(Y.defining_ideal().gens()[0],
                          (x, -2, 2), (y, -2, 2), axes_labels=['x', 'y'])
        sphinx_plot(p)

    Strict transform on chart 0:

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 2, names=['x', 'y'])
        x, y = X.coordinate_ring().gens()
        Y = X.subscheme(x**2 + y**3)
        Yr = resolve(Y).domain()
        key = 0
        chart = Yr.ambient.smooth_chart(key)
        v0, v1 = chart.coordinate_ring.gens()
        f = Yr.ideal(key).gens()[0]
        p = implicit_plot(f, (v0, -2, 2), (v1, -2, 2),
                          axes_labels=[str(v0), str(v1)])
        sphinx_plot(p)

    Strict transform on chart 1:

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 2, names=['x', 'y'])
        x, y = X.coordinate_ring().gens()
        Y = X.subscheme(x**2 + y**3)
        Yr = resolve(Y).domain()
        key = 1
        chart = Yr.ambient.smooth_chart(key)
        v0, v1 = chart.coordinate_ring.gens()
        f = Yr.ideal(key).gens()[0]
        p = implicit_plot(f, (v0, -2, 2), (v1, -2, 2),
                          axes_labels=[str(v0), str(v1)])
        sphinx_plot(p)

    The node resolves after one weighted blow-up::

        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Y = X.subscheme(x*y)
        sage: R, steps = resolve(Y, track_steps=True)
        sage: Yr = R.domain()
        sage: print(Yr)
        Orbifold subscheme of Orbifold scheme with 2 chart(s) over Affine Space of dimension 2 over Rational Field described in 2 chart(s)
        sage: Yr.is_smooth()
        True
        sage: len(steps)
        1
        sage: sorted(Yr.ambient.smooth_charts())
        [0, 1]

    Starting node:

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 2, names=['x', 'y'])
        x, y = X.coordinate_ring().gens()
        Y = X.subscheme(x*y)
        p = implicit_plot(Y.defining_ideal().gens()[0],
                          (x, -2, 2), (y, -2, 2), axes_labels=['x', 'y'])
        sphinx_plot(p)

    Strict transform on chart 0:

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 2, names=['x', 'y'])
        x, y = X.coordinate_ring().gens()
        Y = X.subscheme(x*y)
        Yr = resolve(Y).domain()
        key = 0
        chart = Yr.ambient.smooth_chart(key)
        v0, v1 = chart.coordinate_ring.gens()
        f = Yr.ideal(key).gens()[0]
        p = implicit_plot(f, (v0, -2, 2), (v1, -2, 2),
                          axes_labels=[str(v0), str(v1)])
        sphinx_plot(p)

    Strict transform on chart 1:

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 2, names=['x', 'y'])
        x, y = X.coordinate_ring().gens()
        Y = X.subscheme(x*y)
        Yr = resolve(Y).domain()
        key = 1
        chart = Yr.ambient.smooth_chart(key)
        v0, v1 = chart.coordinate_ring.gens()
        f = Yr.ideal(key).gens()[0]
        p = implicit_plot(f, (v0, -2, 2), (v1, -2, 2),
                          axes_labels=[str(v0), str(v1)])
        sphinx_plot(p)

    The Whitney umbrella resolves after two weighted blow-ups::

        sage: X.<x,y,z> = AffineSpace(QQ, 3)
        sage: Y = X.subscheme(x^2 + y^2*z)
        sage: R, steps = resolve(Y, track_steps=True)
        sage: Yr = R.domain()
        sage: Yr.is_smooth()
        True
        sage: len(steps)
        2
        sage: sorted(Yr.ambient.smooth_charts())
        [(0, 0), (1, 0), (2, 0), (2, 1)]

    Starting Whitney umbrella:

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 3, names=['x', 'y', 'z'])
        x, y, z = X.coordinate_ring().gens()
        Y = X.subscheme(x**2 + y**2*z)
        p = implicit_plot3d(SR(Y.defining_ideal().gens()[0]),
                            (x, -1, 1), (y, -1, 1), (z, -1, 1),
                            plot_points=35)
        sphinx_plot(p)

    Strict transform on chart ``(0, 0)``:

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 3, names=['x', 'y', 'z'])
        x, y, z = X.coordinate_ring().gens()
        Y = X.subscheme(x**2 + y**2*z)
        Yr = resolve(Y).domain()
        key = (0, 0)
        chart = Yr.ambient.smooth_chart(key)
        v0, v1, v2 = chart.coordinate_ring.gens()
        f = Yr.ideal(key).gens()[0]
        p = implicit_plot3d(SR(f), (v0, -1, 1), (v1, -1, 1), (v2, -1, 1),
                            plot_points=35)
        sphinx_plot(p)

    Strict transform on chart ``(1, 0)``:

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 3, names=['x', 'y', 'z'])
        x, y, z = X.coordinate_ring().gens()
        Y = X.subscheme(x**2 + y**2*z)
        Yr = resolve(Y).domain()
        key = (1, 0)
        chart = Yr.ambient.smooth_chart(key)
        v0, v1, v2 = chart.coordinate_ring.gens()
        f = Yr.ideal(key).gens()[0]
        p = implicit_plot3d(SR(f), (v0, -1, 1), (v1, -1, 1), (v2, -1, 1),
                            plot_points=35)
        sphinx_plot(p)

    Strict transform on chart ``(2, 0)``:

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 3, names=['x', 'y', 'z'])
        x, y, z = X.coordinate_ring().gens()
        Y = X.subscheme(x**2 + y**2*z)
        Yr = resolve(Y).domain()
        key = (2, 0)
        chart = Yr.ambient.smooth_chart(key)
        v0, v1, v2 = chart.coordinate_ring.gens()
        f = Yr.ideal(key).gens()[0]
        p = implicit_plot3d(SR(f), (v0, -1, 1), (v1, -1, 1), (v2, -1, 1),
                            plot_points=35)
        sphinx_plot(p)

    Strict transform on chart ``(2, 1)``:

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 3, names=['x', 'y', 'z'])
        x, y, z = X.coordinate_ring().gens()
        Y = X.subscheme(x**2 + y**2*z)
        Yr = resolve(Y).domain()
        key = (2, 1)
        chart = Yr.ambient.smooth_chart(key)
        v0, v1, v2 = chart.coordinate_ring.gens()
        f = Yr.ideal(key).gens()[0]
        p = implicit_plot3d(SR(f), (v0, -1, 1), (v1, -1, 1), (v2, -1, 1),
                            plot_points=35)
        sphinx_plot(p)

    A singular projective curve is resolved chart by chart::

        sage: P = ProjectiveSpace(QQ, 2, names=['u', 'v', 'w'])
        sage: u, v, w = P.coordinate_ring().gens()
        sage: Y = P.subscheme(u^2*w - v^3)
        sage: R, steps = resolve(Y, track_steps=True)
        sage: Yr = R.domain()
        sage: Yr.is_smooth()
        True
        sage: len(steps)
        1
        sage: sorted(Yr.ambient.smooth_charts())
        [(0, 0), (1, 0), (2, 0), (2, 1)]

    Starting projective cusp on affine patch 0:

    .. PLOT::

        from ResolutionOfSingularities import *
        P = ProjectiveSpace(QQ, 2, names=['u', 'v', 'w'])
        u, v, w = P.coordinate_ring().gens()
        Y = P.subscheme(u**2*w - v**3)
        U = Y.affine_patch(0)
        v0, v1 = U.ambient_space().coordinate_ring().gens()
        p = implicit_plot(U.defining_ideal().gens()[0],
                          (v0, -2, 2), (v1, -2, 2),
                          axes_labels=[str(v0), str(v1)])
        sphinx_plot(p)

    Starting projective cusp on affine patch 1:

    .. PLOT::

        from ResolutionOfSingularities import *
        P = ProjectiveSpace(QQ, 2, names=['u', 'v', 'w'])
        u, v, w = P.coordinate_ring().gens()
        Y = P.subscheme(u**2*w - v**3)
        U = Y.affine_patch(1)
        v0, v1 = U.ambient_space().coordinate_ring().gens()
        p = implicit_plot(U.defining_ideal().gens()[0],
                          (v0, -2, 2), (v1, -2, 2),
                          axes_labels=[str(v0), str(v1)])
        sphinx_plot(p)

    Starting projective cusp on affine patch 2:

    .. PLOT::

        from ResolutionOfSingularities import *
        P = ProjectiveSpace(QQ, 2, names=['u', 'v', 'w'])
        u, v, w = P.coordinate_ring().gens()
        Y = P.subscheme(u**2*w - v**3)
        U = Y.affine_patch(2)
        v0, v1 = U.ambient_space().coordinate_ring().gens()
        p = implicit_plot(U.defining_ideal().gens()[0],
                          (v0, -2, 2), (v1, -2, 2),
                          axes_labels=[str(v0), str(v1)])
        sphinx_plot(p)

    Strict transform on chart ``(0, 0)``:

    .. PLOT::

        from ResolutionOfSingularities import *
        P = ProjectiveSpace(QQ, 2, names=['u', 'v', 'w'])
        u, v, w = P.coordinate_ring().gens()
        Y = P.subscheme(u**2*w - v**3)
        Yr = resolve(Y).domain()
        key = (0, 0)
        chart = Yr.ambient.smooth_chart(key)
        v0, v1 = chart.coordinate_ring.gens()
        f = Yr.ideal(key).gens()[0]
        p = implicit_plot(f, (v0, -2, 2), (v1, -2, 2),
                          axes_labels=[str(v0), str(v1)])
        sphinx_plot(p)

    Strict transform on chart ``(1, 0)``:

    .. PLOT::

        from ResolutionOfSingularities import *
        P = ProjectiveSpace(QQ, 2, names=['u', 'v', 'w'])
        u, v, w = P.coordinate_ring().gens()
        Y = P.subscheme(u**2*w - v**3)
        Yr = resolve(Y).domain()
        key = (1, 0)
        chart = Yr.ambient.smooth_chart(key)
        v0, v1 = chart.coordinate_ring.gens()
        f = Yr.ideal(key).gens()[0]
        p = implicit_plot(f, (v0, -2, 2), (v1, -2, 2),
                          axes_labels=[str(v0), str(v1)])
        sphinx_plot(p)

    Strict transform on chart ``(2, 0)``:

    .. PLOT::

        from ResolutionOfSingularities import *
        P = ProjectiveSpace(QQ, 2, names=['u', 'v', 'w'])
        u, v, w = P.coordinate_ring().gens()
        Y = P.subscheme(u**2*w - v**3)
        Yr = resolve(Y).domain()
        key = (2, 0)
        chart = Yr.ambient.smooth_chart(key)
        v0, v1 = chart.coordinate_ring.gens()
        f = Yr.ideal(key).gens()[0]
        p = implicit_plot(f, (v0, -2, 2), (v1, -2, 2),
                          axes_labels=[str(v0), str(v1)])
        sphinx_plot(p)

    Strict transform on chart ``(2, 1)``:

    .. PLOT::

        from ResolutionOfSingularities import *
        P = ProjectiveSpace(QQ, 2, names=['u', 'v', 'w'])
        u, v, w = P.coordinate_ring().gens()
        Y = P.subscheme(u**2*w - v**3)
        Yr = resolve(Y).domain()
        key = (2, 1)
        chart = Yr.ambient.smooth_chart(key)
        v0, v1 = chart.coordinate_ring.gens()
        f = Yr.ideal(key).gens()[0]
        p = implicit_plot(f, (v0, -2, 2), (v1, -2, 2),
                          axes_labels=[str(v0), str(v1)])
        sphinx_plot(p)

    REFERENCES:

    .. [ATW2024] Abramovich, D., Temkin, M. and Włodarczyk, J.,
       *Functorial embedded resolution via weighted blowings up*,
       Algebra and Number Theory, Vol. 18, No. 8, pp. 1557-1587,
       2024. :doi:`10.2140/ant.2024.18.1557`
    """
    if Y.is_smooth():
        resolution = Resolution(Y, Y, OrbifoldMorphism.identity(Y))
        if track_steps:
            return resolution, ()
        return resolution

    if max_steps <= 0:
        raise RuntimeError("resolution did not terminate within max_steps")

    Z = AssociatedCenter(Y)
    B, phi = WeightedBlowup(Y, Z)
    Y_next = strict_transform(B, Y)

    if track_steps:
        sub_resolution, sub_steps = resolve(
            Y_next, max_steps - 1, track_steps=True
        )
    else:
        sub_resolution = resolve(Y_next, max_steps - 1, track_steps=False)
        sub_steps = ()

    Y_resolved = sub_resolution.domain()
    sigma = OrbifoldMorphism(
        Y_resolved,
        Y,
        chart_maps=sub_resolution.chart_maps,
        proper=sub_resolution.is_proper() and phi.is_proper(),
        surjective=sub_resolution.is_surjective() and phi.is_surjective(),
        isomorphism_outside_singular_locus=(
            sub_resolution.is_isomorphism_outside_singular_locus()
            and phi.is_isomorphism_outside_singular_locus()
        ),
    )
    resolution = Resolution(Y_resolved, Y, sigma)
    if track_steps:
        return resolution, ((B, Z, phi),) + sub_steps
    return resolution
