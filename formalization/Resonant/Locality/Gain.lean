module
public import Resonant.Locality.Distance

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


lemma action_sub {p y w z : X B} (hy : Acts h p y (a • y + z))
    (hw : Acts h p w (b • w)) (s : ℝ) :
    Acts h p (y - s • w) (a • (y - s • w) + (z + (a-b) • s • w)) := by
  have hh := hy.sub (hw.smul s)
  rw [smul_sub,sub_smul,smul_comm b s]
  convert hh using 1
  abel

lemma resolvent_eq {p y z : X B} (hh : 0 < h) (hy : Acts h p y (a • y + z)) :
    y = Folds.S B (((h^3)⁻¹ • (Folds.V (h^3) p + h • a • (1:X B)))*y + (h^3)⁻¹ • h • z) := by
  rw [smul_mul_assoc,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,← smul_add,
    add_assoc,← smul_add,map_smul,← Acts.iff_eq.mp hy,inv_smul_smul₀ (pow_ne_zero _ hh.ne')]

lemma action_gain (hp : Cost R false p) (ha : Cost R false α) (hq : Cost R true q)
    {z : ι → X B} (hl : Cost R true (fun i => emb B (z i)))
    (he : ∀ᶠ i in R.l, Acts (R.h i) (p i) (z i) (α i • z i + q i)) :
    Cost R true z := by
  have h₁ : Cost R false (fun i => (R.h i ^ 3)⁻¹) := by
    refine (Cost.power R (-(3:ℕ):ℝ)).congr ?_
    filter_upwards [R.pos] with i hi
    rw [Real.rpow_neg hi.le,Real.rpow_natCast]
  have hc := (potential_jets (n := 0) (u := p) (R := R) hp).value
  have hm := (hc.add (((Cost.const R (1:X B)).smul ha).smul (Cost.h R))).smul h₁
  refine Isolate.gain_continuous hm ((hq.smul (Cost.h R)).smul h₁) hl ?_
  exact (R.pos.and he).mono fun _ hi => resolvent_eq hi.1 hi.2

variable {L : ℝ} {I : ι → ℕ}
namespace Aligned
variable (H : Aligned R v B B' D U V F G S a L I α β Y W)
include H

lemma sup (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f) :
    Cost R true (delta B' (band B'.d D b) f Y W) := by
  have hr := H.bridge.residual H.left hf (hf'.support H.bridge.right.label)
  have he := hr.add (Isolate.mult_cost H.close
    (H.right.cost.smul (sign_cost R (band B'.d D b) Y W)))
  apply action_gain (H.bridge.right.jets H.along 0).value H.left.value he (H.distance hf hf')
  filter_upwards [H.bridge.quasi H.left hf (hf'.support H.bridge.right.label) 1,H.right.acts,
    R.pos] with i hi hh hp
  obtain ⟨A⟩ := resolution B' hp hi.regular
  have hv := hi.action A
  rw [base_sample A] at hv
  exact action_sub hv hh _

end Aligned

end Corner.Locality
