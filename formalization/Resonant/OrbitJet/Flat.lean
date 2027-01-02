module
public import Resonant.OrbitJet.Unique
public import Resonant.Locality.Low

@[expose] public noncomputable section
namespace Corner.OrbitJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Outside Zoom Locality Flatten
variable {N i j k n : ℕ} {x y z : E N} {d : Data N} {D : Set (E N)}
  {f p : Field N} {U V : Family N} {W : Coeff N} {v : Normal}
  {a b c h t s r K : ℝ} {g : E N ≃ₗᵢ[ℝ] E N}
  {ι : Type} {l : Filter ι} {τ : ι → ℝ} {X : ι → E N}

lemma peak (hd : Geometry d) (hh : 0 < h) (ha : 0 < a)
    (hu : ClassicalField d (U h)) (hv : ClassicalField d (V h))
    (hx : x ∈ d.closed) (hz : a ≤ Z d U h x) (hz' : a ≤ Z d V h x)
    (hm : ∀ y ∈ d.closed, |(U h - V h) y| ≤ |(U h - V h) x|) :
    a * |(U h - V h) x| ≤ h * (|residual d U h x| + |residual d V h x|) := by
  let w := U h - V h
  have he : ((Z d U h x + Z d V h x)/2)*w x =
      h*(residual d U h x - residual d V h x) + h^2*Lap w x := by
    have he : Lap w x = Lap (U h) x - Lap (V h) x := lap_sub (hu.1 _ hx) (hv.1 _ hx)
    rw [he,show w x = U h x - V h x from rfl,Z,Z,residual,residual,F,F]
    field_simp
    ring
  by_cases hw : w x = 0
  · change a*|w x| ≤ _
    rw [hw,abs_zero,mul_zero]
    positivity
  have ht := peak_product hd hx (Nonlinear.sub_classical hu hv) hm
  have hl : w x * Lap w x ≤ 0 := ht
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hw)
  calc
    _ = a * (w x)^2 := by change a * |w x| * |w x| = _; rw [mul_assoc,← sq,sq_abs]
    _ ≤ ((Z d U h x + Z d V h x)/2)* (w x)^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ h*(residual d U h x - residual d V h x) * w x := by
      rw [sq,← mul_assoc,he,add_mul]
      exact add_le_of_nonpos_right (by rw [mul_assoc,mul_comm (Lap w x)]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hl)
    _ ≤ _ := (le_abs_self _).trans (by
      rw [abs_mul,abs_mul,abs_of_pos hh]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_sub ..) hh.le) (abs_nonneg _))

lemma from_core (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hu : Reference v d D U) (n : ℕ) :
    ∃ a > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ g, Action d D g → ∀ x ∈ d.closed,
      Z d U h x ≤ a → |U h x - U h (g x)| ≤ h^n := by
  obtain ⟨a,ha,C,hC,hg⟩ := low_region hd hv hD hu
  refine ⟨a,ha,?_⟩
  filter_upwards [hg,inner hv hd hD hu n,Ioo_mem_nhdsGT one_pos,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (show 0 < (C^2)⁻¹ by positivity))]
    with h hl hi hh hb g H x hx hz
  have hp := hh.1
  have hs : C*h ≤ Real.sqrt h := (Real.le_sqrt (by positivity) hp.le).mpr (by
    rw [mul_pow,pow_two h,← mul_assoc]
    have ht : C^2*h ≤ 1 := by
      rw [mul_comm,← le_div_iff₀ (by positivity),one_div]
      exact hb
    exact (mul_le_mul_of_nonneg_right ht hp.le).trans_eq (one_mul _))
  have h₁ : x ∈ coreTube d d.surface h := by
    obtain ⟨y,hy,r,hr,rfl⟩ := hl x hx hz
    exact ⟨y,hD.1 hy,r,Icc_subset_Icc (neg_le_neg hs) hs hr,rfl⟩
  have he : U h x - U h (g x) = h/2*(Z d U h x - Z d U h (g x)) := by
    rw [Z,Z,H.mean]
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos (half_pos hp)]
  exact (mul_le_mul_of_nonneg_left (hi g H x h₁) (half_pos hp).le).trans
    (mul_le_of_le_one_left (pow_nonneg hp.le _) (by linarith [hh.2]))

theorem flat (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hu : Reference v d D U) (K : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ g, Action d D g → Action d D g.symm →
      ∀ x ∈ d.closed, |U h x - U h (g x)| ≤ h^K := by
  obtain ⟨n,hn⟩ := exists_nat_gt K
  obtain ⟨a,ha,hf⟩ := from_core hv hd hD hu n
  filter_upwards [hf,smoothN hu.1,residual_value hu.2.1 K,Ioo_mem_nhdsGT one_pos,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (half_pos ha))] with h hi hs hr hh ht g H G x hx
  let V := pull U g
  have hc : ClassicalField d (V h) := H.classical hs.1
  obtain ⟨y,hy,hm⟩ := hd.compact.exists_isMaxOn ⟨x,hx⟩
    (Nonlinear.classical_cont (Nonlinear.sub_classical hs.1 hc)).abs
  refine (show _ ≤ |(U h-V h) y| from hm hx).trans ?_
  have hp := hh.1
  have ht' : h^n ≤ h^K := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp hh.2.le hn.le
  rcases le_total (Z d U h y) a with hh'|hh'
  · exact (hi g H _ hy hh').trans ht'
  rcases le_total (Z d U h (g y)) a with hh''|hh''
  · have hl := hi g.symm G (g y) (H.closed _ hy) hh''
    rw [g.symm_apply_apply,abs_sub_comm] at hl
    exact hl.trans ht'
  have hz : Z d V h y = Z d U h (g y) := by simp [V,pull,Z,H.mean]
  apply le_of_mul_le_mul_left _ ha
  refine (peak hd hp ha hs.1 hc hy hh' (hz.symm ▸ hh'') (fun _ h => hm h)).trans ?_
  rw [show residual d V h y = residual d U h (g y) from H.res _ _]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hr _ hy) (hr _ (H.closed _ hy))) hp.le).trans
    (by rw [← two_mul,← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith [show h ≤ a/2 from ht]) (Real.rpow_nonneg hp.le _))

end Corner.OrbitJet
