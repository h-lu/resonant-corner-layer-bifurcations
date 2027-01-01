module
public import Resonant.ReverseWaves.Tests

@[expose] public noncomputable section
namespace Corner.ReverseWaves
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}
open Crossing Up
open StaticFrames Coverage
variable {D : Set (E N)} {P₀ : Feet N r₀} {α θ : ι → ℝ} {e₀ : ι → Fin k → Packet r₀} {b₀ : ι → Fin k → Field N} {S : ℝ}
open BandTransfer ReverseTransfer LogBounds DirectTransfer
variable {l₀ : ι → Fin k → ℝ} {f₀ : ι → Fin k → Field N}
    {v₀ p₀ : ι → Fin k → X B} {ℓ : ι → ℝ}
    {F₀ : ι → Frame B m} {M₀ : ι → MatrixR m} {Ξ₀ : ι → Fin k → E m}
variable {d x' : Fin k → E k} {d₀ x₀ : ι → Fin k → E k} {l : Fin k → ℝ}
variable {g₀ : ι → Fin k → Field N}

open PacketBounds FrameMatch
variable {S₁ : Meridian.Scale} {g₁ g₂ : ι → Field N} {U₁ U₂ : ι → Packet r₀}
    {u₁ u₂ : Packet r₀}
variable {g₃ g₄ : ι → Field N} {π₀ : ι → E k} {Y₁ : ι → Packet r₀}
open Azimuthal (truncate both)
variable {V₁ V₂ : ι → Fin r₀ → JetPull.Slot → ℝ}
    {A₃ A₄ : ι → Fin k → Fin r₀ → JetPull.Slot → ℝ}
    {J₀ : ι → Finset ℤ}
open JetPull ChartMeasure
variable {A₅ : ι → Slot → ℝ} {p₃ : ι → Slot} {φ₃ : Slot → ℝ}

lemma bound (hr : 0 ≤ r) (ho : ∀ p, r < |p.1| → φ₃ p = 0)
    (hh : ∀ p ∈ ChartDomain.box r, ‖φ₃ p‖ ≤ a) :
    ‖ChartMeasure.mean (φ₃ * φ₃)‖ ≤ a ^ 2 * (2*r) := by
  have hv : volume.real arc = period := by
    simp [arc,Measure.real,Real.volume_Ico,Meridian.positive.le]
  have hm : volume arc < ⊤ := measure_mono Ico_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top
  have hd : volume.real (Icc (-r) r) = 2*r := by
    simp [Measure.real,Real.volume_Icc,sub_neg_eq_add,← two_mul,hr]
  unfold ChartMeasure.mean
  rw [norm_div,Real.norm_of_nonneg (sq_nonneg _),div_le_iff₀ (pow_pos Meridian.positive 2),
    sq period,← mul_assoc,← hv]
  apply norm_setIntegral_le_of_norm_le_const hm
  intro x hx
  apply norm_setIntegral_le_of_norm_le_const hm
  intro t ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-r) r)
    (fun z hz => by rw [Pi.mul_apply,ho (z,x,t) (lt_of_not_ge (fun h => hz (abs_le.mp h))),zero_mul]),← hd]
  refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun z hz => ?_
  rw [Pi.mul_apply,← sq,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hh (z,x,t) ⟨hz,Ico_subset_Icc_self hx,Ico_subset_Icc_self ht⟩) _

lemma max (hr : 0 ≤ r) (hc : Continuous φ₃) :
    ∃ p ∈ ChartDomain.box r, ∀ q ∈ ChartDomain.box r, ‖φ₃ q‖ ≤ ‖φ₃ p‖ := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) period := ⟨le_rfl,Meridian.positive.le⟩
  exact (ChartDomain.compact_box r).exists_isMaxOn
    ⟨(0,0,0),⟨neg_nonpos.mpr hr,hr⟩,h₀,h₀⟩ hc.norm.continuousOn

lemma log_cost (R : Regime ι) : Cost R false (fun i => Rlog (R.h i)) := by
  have hh := RankOne.inv_power R 1
  apply Cost.of_le hh
  filter_upwards [R.pos,R.down.eventually Strip.log_pos,
    ((LogTail.shrink 1).comp R.down).eventually (Iic_mem_nhds zero_lt_one)] with i hi hl ht
  have ha : R.h i * Rlog (R.h i) ≤ 1 := by simpa using ht
  rw [Real.rpow_one,Real.norm_of_nonneg hl.le,Real.norm_of_nonneg (inv_pos.mpr hi).le,
    ← one_div,le_div_iff₀ hi, mul_comm]
  exact ha

theorem mean_small (hv : ∀ᶠ i in R.l, Continuous (A₅ i) ∧ Azimuthal.Thin (R.h i) (A₅ i))
    (he : ∀ w : ι → Slot, (∀ᶠ i in R.l, w i ∈ ChartDomain.box (Rlog (R.h i)/2)) →
      Cost R true (fun i => A₅ i (w i))) :
    Cost R true (fun i => ChartMeasure.mean (A₅ i * A₅ i)) := by
  choose! w hw hm using fun i (hi : 0 < Rlog (R.h i)) (hc : Continuous (A₅ i)) =>
    max (half_pos hi).le hc
  have hl := R.down.eventually Strip.log_pos
  have hh := he w (by filter_upwards [hv,hl] with i hi hp using hw i hp hi.1)
  refine Cost.of_le ((hh.mul hh.bounded).mul (log_cost R)) ?_
  filter_upwards [hv,hl] with i hi hp
  have h₁ := bound (half_pos hp).le hi.2 (hm i hp hi.1)
  rw [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] at h₁
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hp.le,← sq ‖A₅ i (w i)‖]
  exact h₁

theorem mass_small (hv : ∀ j, ∀ᶠ i in R.l, Continuous (V₁ i j) ∧ Azimuthal.Thin (R.h i) (V₁ i j))
    (he : ∀ j, ∀ w : ι → Slot, (∀ᶠ i in R.l, w i ∈ ChartDomain.box (Rlog (R.h i)/2)) →
      Cost R true (fun i => V₁ i j (w i))) :
    Cost R true (fun i => ChartMeasure.mass (V₁ i) (V₁ i)) :=
  Cluster.sum_cost Finset.univ (fun j => mean_small (A₅ := fun i => V₁ i j) (hv j) (he j))

end Corner.ReverseWaves
