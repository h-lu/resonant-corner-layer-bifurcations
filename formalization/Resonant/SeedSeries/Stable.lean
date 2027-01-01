module
public import Resonant.SeedSeries.Shape

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
open NormalODE
variable {ρ : Field N}

structure Stable (O : Set (E N)) (S : Field N → Prop) : Prop where
  smooth : ∀ {p}, S p → Smooth O p
  times : ∀ {p q}, Rot O p → S q → S (p*q)
  d : ∀ {p}, S p → S (radialD p)
  lap : ∀ {p}, S p → S (Lap p)

lemma Patch.rot (ho : Patch O) : Stable O (Rot O) :=
  ⟨fun hp => hp.smooth,fun hp hq => hp.mul hq,fun hp => hp.d ho,fun hp => hp.lap ho⟩

lemma Patch.quad (ho : Patch O) (hN : 1 ≤ N) : Stable O (Quad O) :=
  ⟨fun hp => hp.smooth,fun hp hq => Quad.mul hp hq,fun hp => hp.d ho hN,
    fun hp => hp.lap ho hN⟩

lemma Patch.free (ho : Patch O) : Stable O (Smooth O) :=
  ⟨fun hp => hp,fun hp hq _ hx => (hp.smooth _ hx).mul (hq _ hx),
    fun hp _ hx => d_smooth (ho.ne hx) (hp _ hx),fun hp _ hx => Zoom.lap_inf (hp _ hx)⟩

lemma Rot.mix (hp : Rot O p) (ho : Patch O) : Rot O (SeedSeries.mix p) :=
  (ho.curv_rot.mul hp).add ((Rot.const _ 2).mul (hp.d ho))

lemma Span.mixed_rot (hy : Span O (Rot O) Y) (ho : Patch O) :
    Span O (Rot O) (RefBuild.mixed rho Y) :=
  hy.mixed ho fun _ _ _ hp hf => Span.atom (hp.mix ho).smooth (hp.mix ho) hf

lemma Span.slow_rot (hy : Span O (Rot O) Y) (ho : Patch O) :
    Span O (Rot O) (RefBuild.slow Y) :=
  hy.slow ho fun _ _ _ hp hf => Span.atom (hp.lap ho).smooth (hp.lap ho) hf

end Corner.SeedSeries
