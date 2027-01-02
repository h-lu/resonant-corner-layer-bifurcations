module
public import Resonant.Cluster.Center
public import Resonant.Mixed.Reference
public import Resonant.Isolate.Drift
public import Resonant.RankOne.Ranges
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
structure Setting (β : Weight B) (U : Family N) (c : Line) : Prop where
  source : ∃ v D, Calibrated v ∧ Label B.d D ∧ Reference v B.d D U
  weight : Multiplier B.d β.field c

def base (B : Base N) (U : Family N) (R : Regime ι) := fun i => ref B U (R.h i)

lemma Spectrum.ref_eq (A : Spectrum β U h) (ht : At B U h) : A.base = ref B U h :=
  ContinuousMap.ext fun x => (A.base_eq x).symm.trans (LogBounds.ref_real ht x)

lemma pot_eq (ht : At B U h) : pot (h^3) (ref B U h) = potential B U h := by
  have he : ht.spectrum.base = ref B U h :=
    ContinuousMap.ext fun x => (ht.spectrum.base_eq x).symm.trans (LogBounds.ref_real ht x)
  rw [ht.potential,he]

namespace Setting
variable (E : Setting β U c)
include E

lemma smooth : SmoothN B.d U := by
  obtain ⟨v,D,_,_,hu⟩ := E.source
  exact hu.1

lemma regular (R : Regime ι) : ∀ᶠ i in R.l, At B U (R.h i) := by
  obtain ⟨ε,he,hg⟩ := interval B E.smooth
  exact (R.down.eventually (Ioo_mem_nhdsGT he)).mono fun _ hi => hg _ hi

lemma clock (ht : Tendsto τ R.l (𝓝 0)) :
    ∀ᶠ i in R.l, At B U (timeH (R.h i) (τ i)) :=
  E.regular (move ht)

lemma pot_path (ht : Tendsto τ R.l (𝓝 0)) (n j : ℕ) :
    Fields R τ false n j (timePot B U R) := by
  obtain ⟨v,D,hv,hl,hu⟩ := E.source
  exact potential_jets hv hl hu ht n j

lemma potential_cost (R : Regime ι) :
    Cost R false (fun i => potential B U (R.h i)) := by
  have hp := E.pot_path (R := R) (τ := fun _ => 0) tendsto_const_nhds 0 0
  simpa only [timePot,timeH,Real.exp_zero,mul_one] using hp.base.val

lemma scale (R : Regime ι) : Scale R R.h (base B U R) :=
  ⟨Cost.pow R 2,inv_sq R,(E.potential_cost R).congr ((E.regular R).mono fun _ hi => pot_eq hi)⟩

lemma err (ht : Tendsto τ R.l (𝓝 0)) (n j : ℕ) :
    Fields R τ true n j (timeErr B U R) := by
  obtain ⟨v,D,_,_,hu⟩ := E.source
  exact flat_error hu.1 hu.2.1 ht n j
end Setting


end Corner.Cluster
