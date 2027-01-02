module
public import Resonant.Locality.Rate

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


lemma Wave.far_cube (M : Wave R v B D U F S a α Y) (hr : 0 < r) :
    Cost R true (fun i => ∫ x in B.d.Ω \ band B.d D r, (Y i x)^3) := by
  let T := B.d.Ω \ band B.d D r
  have ht : T ⊆ B.d.closed := sdiff_subset.trans subset_closure
  have he : FlatOnSet R (fun _ => T) Y :=
    fun K => (M.off hr K).mono fun _ hi _ hx => hi _ ⟨subset_closure hx.1,hx.2⟩
  have hv := point_cost ht M.read M.cost
  apply flat_integral (finite_vol B.ok (show T ⊆ B.d.Ω from sdiff_subset))
  apply flat_iff.mpr
  refine (((flat_iff.mp he).mul hv).mul hv).congr ?_
  exact Eventually.of_forall fun p => by simp only [eval]; ring

variable {L : ℝ} {I : ι → ℕ}
namespace Aligned
variable (H : Aligned R v B B' D U V F G S a L I α β Y W)
include H

lemma cubic_match (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f) :
    FlatOnSet R (fun _ => band B.d D b) (fun i x =>
      Y i x ^ 3 - choice (band B.d D b) Y W i * W i x ^ 3) := by
  let T := band B.d D b
  have ht : T ⊆ B.d.closed :=
    (band_domain B.ok H.bridge.left.label (hf.lt.trans hf.stop)).trans subset_closure
  have ht' : T ⊆ B'.d.closed := by
    rw [show T = band B'.d D b from H.bridge.same_band b]
    exact (band_domain B'.ok H.bridge.right.label (hf'.lt.trans hf'.stop)).trans subset_closure
  have h₁ := point_cost ht H.left.read H.left.cost
  have h₂ := point_cost ht' H.right.read H.right.cost
  have hm := H.square hf hf'
  apply flat_iff.mpr
  refine (((signed_sq h₁ h₂ hm).mul h₁).add (((flat_iff.mp hm).mul h₂).mul h₂)).congr ?_
  exact Eventually.of_forall fun _ => by simp only [eval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring

lemma cubic_close (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f) :
    Cost R true (fun i =>
      cube B.d (Y i) - choice (band B.d D b) Y W i * cube B'.d (W i)) := by
  let T := band B.d D b
  have hm : MeasurableSet T := (band_open B.ok H.bridge.left.label (hf.lt.trans hf.stop)).measurableSet
  have hs : T ⊆ B.d.Ω := band_domain B.ok H.bridge.left.label (hf.lt.trans hf.stop)
  have hs' : T ⊆ B'.d.Ω := (show T = band B'.d D b from H.bridge.same_band b).symm ▸
    band_domain B'.ok H.bridge.right.label (hf'.lt.trans hf'.stop)
  have h₁ := flat_integral (finite_vol B.ok hs) (H.cubic_match hf hf')
  have h₂ := (H.left.far_cube hf.start).sub
    ((H.right.far_cube hf'.start).mul_left (sign_cost R T Y W))
  refine (h₁.add h₂).congr ?_
  filter_upwards [H.event] with i hi
  have hy : IntegrableOn (fun x => Y i x ^ 3) B.d.Ω :=
    Counting.int B.ok ((classical_cont hi.2.1.1).pow _)
  have hw : IntegrableOn (fun x => W i x ^ 3) B'.d.Ω :=
    Counting.int B'.ok ((classical_cont hi.2.2.1).pow _)
  simp only [cube,← H.bridge.same_band b,← show T = band B.d D b from rfl]
  rw [integral_sub (hy.mono_set hs) ((hw.mono_set hs').const_mul _),integral_const_mul,
    setIntegral_sdiff hm hy hs,setIntegral_sdiff hm hw hs']
  ring

end Aligned


lemma sign_mode (hm : Mode d h u a ψ) (hs : |s| = 1) :
    Mode d h u a (fun x => s * ψ x) ∧ cube d (fun x => s * ψ x) = s * cube d ψ := by
  have hh : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  refine ⟨⟨Zoom.times_classical hm.1 s,?_,fun x hx => ?_⟩,?_⟩
  · refine Eq.trans ?_ hm.2.1
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change s * ψ x * (s * ψ x) = ψ x * ψ x
    rw [mul_mul_mul_comm,← sq,hh,one_mul]
  · have he := hm.2.2 _ hx
    unfold P Lin at *
    rw [Zoom.lap_mul _ (hm.1.1 _ (subset_closure hx)),← mul_assoc a s,mul_comm a s,
      mul_assoc s a,← he]
    ring
  unfold cube
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (s * ψ x)^3 = s * ψ x^3
  rw [mul_pow,show s^3 = s by rw [pow_succ,hh,one_mul]]

end Corner.Locality
