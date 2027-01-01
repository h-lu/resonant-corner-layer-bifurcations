module
public import Resonant.ShapeBox.Geometry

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

open ShapeTail

def coefficient (B : Block v P) (d : ι → ℝ) (j : ℕ) (l : ι) (u : ShapeCut.Box) :=
  ShapeCut.rad P (B.profile j) (shape d l u,angle u) (axial u)

lemma grow {f : ι → ℝ} (hf : Cost R false f) (n : ℕ) :
    Cost R false (fun l => (f l)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Cost.const R 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

namespace Sample
variable (H : Sample B R d p)
include H

lemma profile_at (j n : ℕ) : Path R (Spot p) false n (coefficient B d j) := by
  have hg : ShapeODE.Growing P.I (j+1:ℕ) (ShapeCut.rad P (B.profile j)) :=
    (ShapeCut.growth B.family (B.profiles.data j)).mono (by omega)
  let a (l : ι) := (d l,(p l).1,(p l).2)
  have hs : Path R a false n (fun _ => ShapeODE.joint (ShapeCut.rad P (B.profile j))) := by
    apply Run.of_iterated (H.inside.mono fun _ hr => hg.reorder (B.inside hr) _ _)
    intro k _
    obtain ⟨C,hC,hb⟩ := hg.estimate B.family.1 B.inside B.compact k
    have hh := grow ((Cost.const R 1).add (Isolate.norm_cost H.cost_z)) (j+1)
    apply Cost.of_le ((Cost.const R C).mul hh)
    filter_upwards [H.inside] with l hl
    exact (hb _ hl _ _).trans (le_abs_self _)
  have hu := (H.shape_path n).prod ((H.z_path n).prod (H.x_path n))
  refine chain (G := fun _ => ShapeODE.joint (ShapeCut.rad P (B.profile j))) ?_ hu
  simpa only [Spot,shape,axial,angle,Real.exp_zero,mul_one,a] using hs

lemma finite_path (m n : ℕ) :
    Path R (Spot p) false n (fun l => ShapeTail.finite P B.profile B.θ B.α (d l) (R.h l) m) := by
  unfold ShapeTail.finite
  apply OperatorJets.sum
  intro j hj
  apply (((H.time_path n).pow (j+1)).mul (H.profile_at (j+1) n)).congr
  filter_upwards [R.zero.eventually (eventually_eventually_nhds.mpr
    (cut_one B.choice.toChosen m))] with l hl
  have hh : Tendsto (time R l) (𝓝 (Spot p l)) (𝓝 (R.h l)) := by
    have ht : Continuous (time R l) := by unfold time; fun_prop
    simpa only [time,Spot,Real.exp_zero,mul_one] using ht.tendsto (Spot p l)
  filter_upwards [hh.eventually hl] with u hu
  unfold term sumTerm scaledTerm
  rw [show B.θ (R.h l*Real.exp u.2.1 / B.α j) = 1 from hu j hj,one_mul]
  rfl

lemma tail_path (n : ℕ) :
    Path R (Spot p) false n (fun l => tail P B.profile B.θ B.α (d l) (R.h l) n) := by
  have he := ((H.inside.and R.scale).and H.band).mono fun l hl =>
    ShapeTail.estimate B.choice B.profiles B.family B.inside hl.1.1 hl.1.2
      (show |(p l).1| ≤ 8*Rlog (R.h l) from hl.2.trans (by
        unfold Rlog; linarith only [sq_nonneg (Real.log (1/R.h l))])) (p l).2 n
  exact Run.of_iterated (he.mono fun _ ht => ht.1) fun k hk =>
    Cost.of_le (Rate.power R (half n)) (he.mono fun _ hi => hi.2 k (hk.trans (Nat.le_succ n)))

end Sample

end Corner.ShapeBox
