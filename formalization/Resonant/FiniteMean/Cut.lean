module
public import Resonant.FiniteMean.Bulk
@[expose] public noncomputable section
namespace Corner.FiniteMean
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

lemma cutoff (hd : Geometry d) (ha : 0 < a) (hb : b < d.r₀) :
    ∃ φ : Field N, ContDiff ℝ ∞ φ ∧ (∀ x ∈ ann d a b, φ x = 1) ∧
      IsCompact (tsupport φ) ∧ tsupport φ ⊆ RefBuild.band d ∧
      ∀ x ∈ tsupport φ, 0 < surfDist d x := by
  obtain ⟨s,hs,hs'⟩ := exists_between ha
  obtain ⟨t,ht,ht'⟩ := exists_between hb
  have ho : IsOpen (surfDist d ⁻¹' Ioo s t) := isOpen_Ioo.preimage (surfDist_cont d)
  have hi : ann d a b ⊆ surfDist d ⁻¹' Ioo s t := preimage_mono (Icc_subset_Ioo hs' ht)
  obtain ⟨φ,hφ,_,he,hc⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho
    (ann_closed d a b) hi
  have hu : tsupport φ ⊆ ann d s t := by
    rw [tsupport,he]
    exact closure_minimal (preimage_mono Ioo_subset_Icc_self) (ann_closed ..)
  exact ⟨φ,hφ,fun x hx => (hc x).mp hx,(ann_compact hd ht' s).of_isClosed_subset
    (isClosed_tsupport _) hu,hu.trans (ann_band hd ht' s),fun _ hx => hs.trans_le (hu hx).1⟩

lemma mask_est (hc : IsCompact (tsupport φ)) (hr : ContDiff ℝ ∞ φ)
    (hf : Est (tsupport φ) 0 a U) (K : Set (E N)) : Est K 0 a (fixed φ * U) := by
  have h₁ := (fixed_est hc (p := φ) (fun _ _ => hr.contDiffAt)).mul hf
  rw [zero_add] at h₁
  have h₂ : Est (tsupport φ)ᶜ 0 a (fixed φ * U) := by
    apply (zero_est _ _ _).congr
    refine Eventually.of_forall fun h x hx => ?_
    filter_upwards [continuousAt_snd.eventually
      (notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport φ from hx))] with z hz
    change 0 = φ z.2 * U z.1 z.2
    rw [hz,Pi.zero_apply,zero_mul]
  exact (h₁.join h₂).restrict (by simp)

lemma Baseline.coefficients (hu : Baseline v d D U) (hd : Geometry d)
    (ha : 0 < a) (hb : b < d.r₀) : Nonempty (Coefficients d U (ann d a b)) := by
  obtain ⟨φ,hφ,he,hc,hs,hn⟩ := cutoff hd ha hb
  have hq : Smooth (tsupport φ) d.q := fun _ hx => hd.gap_smooth _ (hs hx).1
  have hz : ∀ x ∈ tsupport φ, d.q x ≠ 0 := fun x hx => (past_off (hs hx).1 (hn x hx)).2
  have h₁ := mask_est hc hφ (fixed_est hc (off_inv hq hz)) d.closed
  have h₂ := mask_est hc hφ (fixed_est hc (p := fun x => 2*|d.q x|) (fun x hx =>
    contDiffAt_const.mul (off_abs hq hz x hx))) d.closed
  have h₃ := mask_est hc hφ ((const_est _ _ 2).mul (hu.bulk _ hs hc hn)) d.closed
  refine ⟨_,_,_,h₁,h₂,h₃.lower (by norm_num),?_,?_⟩
  · intro h x hx
    have hp := hz x (subset_tsupport _ (show φ x ≠ 0 from (he x hx).trans_ne one_ne_zero))
    change φ x * (2*|d.q x|) * (φ x * (2*|d.q x|)⁻¹) = _
    rw [he x hx,one_mul,one_mul,mul_inv_cancel₀ (by positivity)]
  intro h x hx
  change φ x * (2*|d.q x|) + φ x * (2*(U h x - d.m x)) = _
  rw [he x hx,Data.m]
  ring


end Corner.FiniteMean
