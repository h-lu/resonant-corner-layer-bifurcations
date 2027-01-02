module
public import Resonant.Locality.Aligned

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


lemma flat_integral (ht : volume T < ⊤) (hf : FlatOnSet R (fun _ => T) Y) :
    Cost R true (fun i => ∫ x in T, Y i x) := by
  have hh : Tendsto (fun i => R.h i * volume.real T) R.l (𝓝 0) := by
    simpa using R.zero.mul_const (volume.real T)
  intro K
  filter_upwards [hf (K+1),R.pos,hh.eventually (Iic_mem_nhds zero_lt_one)] with i hi hp he
  refine (norm_setIntegral_le_of_norm_le_const (f := Y i) ht (fun x hx => hi x hx)).trans ?_
  rw [Real.rpow_add_one hp.ne',mul_assoc]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) he

lemma correlation_eq (B : Base N) (hu : ContinuousOn (f*φ) B.d.closed)
    (hw : ContinuousOn ψ B.d.closed) (ht : MeasurableSet T) (hs : T ⊆ B.d.Ω)
    (he : ∀ x ∈ T, f x = 1) : correlation B f φ ψ - overlap T φ ψ =
      ∫ x in B.d.Ω \ T, (f*φ) x * ψ x := by
  have hi : IntegrableOn (fun x => (f*φ) x * ψ x) B.d.Ω := Counting.int B.ok (hu.mul hw)
  rw [setIntegral_sdiff ht hi hs,correlation,Folds.pair_comm,
    pair_rep (read_sample B hu) (read_sample B hw),Pairing,overlap]
  apply congrArg (_ - ·)
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem ht] with x hx
  simp [he x hx]

variable {L : ℝ} {I : ι → ℕ}
namespace Aligned
variable (H : Aligned R v B B' D U V F G S a L I α β Y W)
include H

lemma overlap_flat (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f) :
    Cost R true (fun i => correlation B' f (Y i) (W i) - overlap (band B'.d D b) (Y i) (W i)) := by
  let T := band B'.d D b
  have ho := band_open B'.ok H.bridge.right.label (hf'.lt.trans hf'.stop)
  have hs : T ⊆ B'.d.Ω := (band_sub le_rfl).trans (strip_domain B'.ok H.bridge.right.label
    (hf'.lt.trans hf'.stop))
  have ht : volume (B'.d.Ω \ T) < ⊤ :=
    lt_of_le_of_lt (measure_mono (sdiff_subset.trans subset_closure)) B'.ok.compact.measure_lt_top
  have h₁ := H.left.transfer hf (hf'.support H.bridge.right.label)
  have hf₁ := compact_bound B' (T := B'.d.Ω \ T) (sdiff_subset.trans subset_closure) _
    h₁.cont (h₁.2 0).value
  have hf₂ : FlatOnSet R (fun _ => B'.d.Ω \ T) W :=
    fun k => (H.right.off hf'.start k).mono fun _ hi _ hx => hi _ ⟨subset_closure hx.1,hx.2⟩
  have h₃ : FlatOnSet R (fun _ => B'.d.Ω \ T) (fun i x => (f*Y i) x * W i x) :=
    flat_iff.mpr ((flat_iff.mp hf₂).mul_left hf₁)
  refine (flat_integral ht h₃).congr ?_
  filter_upwards [h₁.cont,H.right.reg.cont] with i hu hw
  exact correlation_eq B' hu hw ho.measurableSet hs fun x hx => hf'.on x (band_sub le_rfl hx)

end Aligned

end Corner.Locality
