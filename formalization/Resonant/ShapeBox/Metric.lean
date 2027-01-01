module
public import Resonant.ShapeBox.Paths

@[expose] public noncomputable section
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : Block v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}

open ShapeAngle (base)
open ShapeKinetic (width radius volume)

structure Valid (P : Revolution) (q : Plane) (t : ℝ) : Prop where
  inside : q.1 ∈ P.I
  bpos : 0 < ShapeKinetic.width P q t
  cpos : 0 < stretch P q t

lemma tube (B : Block v P) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ ρ ∈ B.K, ∀ x, Valid P (ρ,x) t :=
  B.tube.mono fun _ hi ρ hr x => ⟨B.inside hr,(hi ρ hr x).1,(hi ρ hr x).2⟩

abbrev Smooth (G : Plane → ℝ → ℝ) (q : Plane) (t : ℝ) :=
  ContDiffAt ℝ ∞ (Function.uncurry G) (q,t)

namespace Valid
variable (H : Valid P q t) (hf : TorusFamily P)
include H hf

lemma rad : Smooth (ShapeKinetic.radius P) q t :=
  ((ShapeAngle.radius_smooth hf _ H.inside).2 q.2).comp (f := Prod.fst) (q,t) contDiffAt_fst

lemma rad_pos : 0 < ShapeKinetic.radius P q t := (ShapeAngle.frame hf H.inside).pos _

lemma breg : Smooth (ShapeKinetic.width P) q t := by
  have hn := ((ShapeAngle.pulled hf hf.2.2.2.2.1 _ H.inside).2 q.2).comp
    (f := Prod.fst) (q,t) contDiffAt_fst
  exact (H.rad hf).add ((contDiffAt_snd.mul (H.rad hf)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contDiffAt.comp _ hn))

lemma creg : Smooth (stretch P) q t := by
  have hg := ShapeAngle.derivative hf.1 (ShapeAngle.pulled hf hf.2.2.2.1)
  have hn := ShapeAngle.derivative hf.1 (ShapeAngle.pulled hf hf.2.2.2.2.1)
  have hs := ((hg _ H.inside).2 q.2).comp (f := Prod.fst) (q,t) contDiffAt_fst
  have ht := ((hn _ H.inside).2 q.2).comp (f := Prod.fst) (q,t) contDiffAt_fst
  have nz := (ShapeAngle.frame hf H.inside).nz q.2
  have h₀ : deriv (base P q.1).γ q.2 + (t * (base P q.1).a q.2) •
      deriv (base P q.1).n q.2 ≠ 0 := by
    intro h
    have hc := H.cpos
    change 0 < (base P q.1).c (t * (base P q.1).a q.2) q.2 at hc
    simp only [Cylinder.c,h,norm_zero,zero_div,lt_self_iff_false] at hc
  exact ((hs.add ((contDiffAt_snd.mul (H.rad hf)).smul ht)).norm ℝ h₀).div
    (hs.norm ℝ (norm_pos_iff.mp nz)) nz.ne'

lemma log : Smooth (ShapeKinetic.volume P) q t := by
  have hr := ShapeAngle.pos hf H.inside
  have ha := H.rad_pos hf
  have hb := H.bpos
  have hc := H.cpos
  have he : 0 < (ShapeKinetic.radius P q t)^2 * stretch P q t /
      (q.1 * ShapeKinetic.width P q t ^ 1) := by positivity
  exact ((((H.rad hf).pow 2).mul (H.creg hf)).div
    (contDiffAt_fst.fst.mul ((H.breg hf).pow 1))
    (mul_pos hr (pow_pos hb _)).ne').sqrt he.ne' |>.log (Real.sqrt_pos.mpr he).ne'

lemma zreg : Smooth (zz P) q t := ((H.breg hf).div (H.rad hf) (H.rad_pos hf).ne').pow 2

lemma xreg : Smooth (xx P) q t :=
  ((contDiffAt_fst.fst.mul (H.breg hf)).div ((H.rad hf).mul (H.creg hf))
    (mul_pos (H.rad_pos hf) H.cpos).ne').pow 2

lemma twist_reg : Smooth (twist P) q t :=
  (((ShapeAngle.derivative hf.1 (ShapeAngle.radius_smooth hf) _ H.inside).2 q.2).comp
    (f := Prod.fst) (q,t) contDiffAt_fst).div (H.rad hf) (H.rad_pos hf).ne'

end Valid

end Corner.ShapeBox
