module
public import Resonant.Mobile.Weights

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
variable {ι : Type} {l : Filter ι} {P Q : ι → E N → E N} {X : ι → E N}
  {B : ι → Data N}
open Physical Outside
open Locality

lemma weight_large (hc' : c ≤ 1) (hh : h ≤ 1)
    (hf : SliceCut d D a b f)
    (h₀ : x ∈ strip d D b → c*Real.sqrt h ≤ |d.q x|) :
    c*Real.sqrt h/2 ≤ |(f*d.q) x| ∨ c*Real.sqrt h/2 ≤ |(1-f) x| := by
  by_cases he : f x ≤ 1/2
  · right
    have hi := (mul_le_of_le_one_left (Real.sqrt_nonneg h) hc').trans (Real.sqrt_le_one.mpr hh)
    rw [Pi.sub_apply,Pi.one_apply]
    exact (show c*Real.sqrt h/2 ≤ 1-f x by linarith).trans (le_abs_self _)
  have hx := hf.supp (subset_tsupport f (show x ∈ Function.support f from
    (show 0 < f x by linarith).ne'))
  left
  rw [Pi.mul_apply,abs_mul,div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_left (h₀ hx) (by norm_num : 0 ≤ (2:ℝ)⁻¹)).trans
    (mul_le_mul_of_nonneg_right ((show 2⁻¹ ≤ f x by linarith).trans (le_abs_self _)) (abs_nonneg _))

lemma at_peak (hf : Neutral d f) (hd : Geometry d) (k : ℕ) (ha : 0 < a)
    (hL : ∀ x ∈ d.closed, expense f k x ≤ L)
    (h : ℝ) (hh : 0 < h) (U : Family N) (hU : ClassicalField d (U h))
    (hz : ∀ x ∈ d.closed, Z d U h x ≤ 2*a → |f x| ≤ c*h)
    (b : ℝ) (hb : b ≤ a) (u : Field N) (hm : Mode d h (U h) b u)
    (B : ℝ) (_hB : 0 ≤ B) (hsup : SupLE d u B) (x) (hx : x ∈ d.closed) :
    |f x|^k * |u x| ≤ ((|c| + Real.sqrt (L/a) + 1)*h)^k * B := by
  let C := |c| + Real.sqrt (L/a) + 1
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨y,hy,hp⟩ := hd.compact.exists_isMaxOn ⟨x,hx⟩
    (Nonlinear.classical_cont ((hf.power k).times hm.1)).abs
  rw [← abs_pow,← abs_mul,← Pi.pow_apply,← Pi.mul_apply]
  refine le_trans (show _ ≤ |(f^k*u) y| from hp hx) ?_
  by_cases hn : (f^k*u) y = 0
  · rw [hn,abs_zero]; positivity
  have hi : |f y| ≤ C*h := by
    rcases le_or_gt (Z d U h y) (2*a) with hl|hl
    · exact (hz _ hy hl).trans (mul_le_mul_of_nonneg_right (by unfold C; linarith [le_abs_self c,Real.sqrt_nonneg (L/a)]) hh.le)
    have he := hf.peak hd hh hU hm hy hn (fun _ h => hp h)
    have hu : expense f k y ≤ L := hL y hy
    have ht : (|f y|/h)^2 ≤ L/a := by
      rw [div_pow,sq_abs,div_le_div_iff₀ (by positivity) ha]
      exact (mul_le_mul_of_nonneg_left (show a ≤ Z d U h y - b by linarith)
        (sq_nonneg _)).trans (he.trans (by rw [mul_comm L]; gcongr))
    have hl' := Real.le_sqrt_of_sq_le ht
    exact (div_le_iff₀ hh).mp (hl'.trans (by unfold C; linarith [abs_nonneg c]))
  rw [Pi.mul_apply,Pi.pow_apply,abs_mul,abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hi _) (hsup _ hy) (abs_nonneg _) (by positivity)


lemma release_scaled (hh : 0 < h) (hc : 0 < c) (hb : 0 < b)
    (hr : b*Real.sqrt h/2 ≤ r) (ht : 0 ≤ t)
    (hn : (2*(c/b))^(2*(n+1))*h ≤ 1) (hs : 0 ≤ s)
    (hm : r^(2*(n+1))*t ≤ (c*h)^(2*(n+1))*s) :
    t ≤ h^n*s := by
  have h₀ : Real.sqrt h/2 ≤ r/b := (le_div_iff₀ hb).mpr (by linarith)
  apply release hh (div_pos hc hb) h₀ ht hn hs
  rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,div_pow,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hm (by positivity)


lemma small_product (a : ℝ) (hb : 0 < b) : ∀ᶠ h in 𝓝[>] (0:ℝ), a*h ≤ b := by
  have ht : Tendsto (fun h : ℝ => a*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Ioi 0) |>.const_mul a |>.tendsto
  exact ht.eventually (Iic_mem_nhds hb)

def Decays (d : Data N) (D : Set (E N)) (a c h : ℝ) (n : ℕ) :=
  ∀ U : Family N, ClassicalField d (U h) →
    (∀ x ∈ d.closed, Z d U h x ≤ 2*a → x ∈ strip d D (c*h)) →
    ∀ b ≤ a, ∀ u, Mode d h (U h) b u → ∀ B ≥ 0, SupLE d u B →
      ∀ x ∈ d.closed, x ∉ coreTube d D h → |u x| ≤ h^n*B

lemma decay_at_cut (hs : SmoothCompactData S) (ha : 0 < a) (hc : 0 < c)
    (hf : ContDiff ℝ ∞ f) (hr : 0 < r) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → SliceCut d D r s f →
      Decays d D a c h n := by
  obtain ⟨C,hC,h⟩ := gap_upper hs
  obtain ⟨b,hb,hb'⟩ := gap_lower hs
  obtain ⟨L,hL,h'⟩ := costs hs hf (2*(n+1))
  let k := |C*c|+Real.sqrt (L/a)+1
  have hk : 0 < k := by unfold k; positivity
  have hm : 0 < min b 1 := lt_min hb one_pos
  filter_upwards [hb',small_product c hr,small_product ((2*(k/min b 1))^(2*(n+1))) one_pos,
    Ioo_mem_nhdsGT one_pos] with t hl ht hn hp d hd D hD hf' U hu hz l h₁ u hu' B hB hsup x hx hx'
  have H := hs.1 _ hd
  have hw := neutral H hD hf'
  have he (z) (hz' : z ∈ d.closed) (hi : Z d U t z ≤ 2*a) :
      |(f*d.q) z| ≤ C*c*t ∧ |(1-f) z| ≤ C*c*t := by
    have hq := hz z hz' hi
    have hsr : z ∈ strip d D r := by
      obtain ⟨y,hy,u,hs',rfl⟩ := hq
      exact ⟨_,hy,_,abs_le.mp ((abs_le.mpr hs').trans ht),rfl⟩
    rw [Pi.mul_apply,Pi.sub_apply,Pi.one_apply,hf'.on _ hsr,one_mul,sub_self,abs_zero,mul_assoc]
    exact ⟨h _ hd _ hD _ (ht.trans_lt (hf'.lt.trans hf'.stop)) _ hq,
      (abs_nonneg _).trans (h _ hd _ hD _ (ht.trans_lt (hf'.lt.trans hf'.stop)) _ hq)⟩
  rcases weight_large (min_le_right b 1) hp.2.le hf' (x := x) (fun hx₀ =>
    (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.sqrt_nonneg _)).trans
      (hl _ hd _ hD _ hf'.stop _ hx₀ hx')) with hw'|hw'
  · exact release_scaled hp.1 hk hm hw' (abs_nonneg _) hn hB
      (at_peak hw.1 H (2*(n+1)) ha (fun _ hy => (h' _ hd _ hy).1) _ hp.1 U hu
        (fun _ hy hi => (he _ hy hi).1) _ h₁ _ hu' _ hB hsup _ hx)
  exact release_scaled hp.1 hk hm hw' (abs_nonneg _) hn hB
    (at_peak hw.2 H (2*(n+1)) ha (fun _ hy => (h' _ hd _ hy).2) _ hp.1 U hu
      (fun _ hy hi => (he _ hy hi).2) _ h₁ _ hu' _ hB hsup _ hx)

theorem exterior (hs : SmoothCompactData S) (ha : 0 < a) (hc : 0 < c) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → Decays d D a c h n := by
  obtain ⟨r,hr,h,_⟩ := common_radius hs
  obtain ⟨F,hF,hf,hc'⟩ := finite_cuts hs hr (show r < 4*r by linarith)
  filter_upwards [(eventually_all_finite hF).mpr
    (fun f hi => decay_at_cut hs ha hc (hf _ hi) hr (s := 4*r) n)] with t ht d hd D hD
  obtain ⟨f,hi,he⟩ := hc' d hd (h _ hd) D hD
  exact ht _ hi d hd D hD he

end Corner.Mobile
