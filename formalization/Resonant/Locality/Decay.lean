module
public import Resonant.Locality.Weights

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}


lemma release (hh : 0 < h) (_hC : 0 < c) (hr : Real.sqrt h/2 ≤ r) (ht : 0 ≤ t)
    (hn : (2*c)^(2*(n+1))*h ≤ 1) (hs : 0 ≤ s)
    (hm : r^(2*(n+1))*t ≤ (c*h)^(2*(n+1))*s) :
    t ≤ h^n*s := by
  have hp : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  refine le_of_mul_le_mul_left ?_ (pow_pos (half_pos hp) (2*(n+1)))
  refine ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos hp).le hr _) ht).trans hm).trans ?_
  have he : c*h = Real.sqrt h/2 * (2*c) * Real.sqrt h := by
    linear_combination -c * Real.sq_sqrt hh.le
  rw [he,mul_pow,mul_pow,pow_mul (Real.sqrt h),Real.sq_sqrt hh.le,pow_succ h]
  calc
    _ = (Real.sqrt h/2)^(2*(n+1)) * (h^n*s) * ((2*c)^(2*(n+1))*h) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hn

def Confined (d : Data N) (D : Set (E N)) (U : Family N) (a c : ℝ) (h : ℝ) :=
  ∀ x ∈ d.closed, Z d U h x ≤ 4*a → x ∈ strip d D (c*h)

lemma confine (hd : Geometry d) (hv : Calibrated v) (hD : Label d D) (hu : Reference v d D U) :
    ∃ a > 0, ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Confined d D U a c h := by
  obtain ⟨b,hb,C,hC,h⟩ := low_region hd hv hD hu
  exact ⟨b/4,by positivity,C,hC,by simpa only [Confined,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] using h⟩

lemma exterior (hd : Geometry d) (hD : Label d D) (ha : 0 < a) (_hc : 0 < c) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ U : Family N, ClassicalField d (U h) →
      (∀ x ∈ d.closed, Z d U h x ≤ 2*a → x ∈ strip d D (c*h)) →
      ∀ b ≤ a, ∀ u, Mode d h (U h) b u → ∀ s ≥ 0, SupLE d u s →
        ∀ x ∈ d.closed, x ∉ coreTube d D h → |u x| ≤ h^n*s := by
  obtain ⟨T⟩ := collar hd
  obtain ⟨b,hb,hb'⟩ := exists_between hd.tube.1
  obtain ⟨r,hr,hr'⟩ := exists_between hb
  obtain ⟨f,hf⟩ := cut hd hD hr hr' hb'
  obtain ⟨hp,hq⟩ := hf.weights hd hD T
  obtain ⟨P,hP,hp'⟩ := hp.bound (c := c) hd (2*(n+1)) ha
  obtain ⟨Q,hQ,hq'⟩ := hq.bound (c := c) hd (2*(n+1)) ha
  have he {k : ℝ} (hk : 0 < k) (l : ℝ) : ∀ᶠ h in 𝓝[>] (0:ℝ), l*h ≤ k := by
    have ht : Tendsto (fun h : ℝ => l*h) (𝓝[>] 0) (𝓝 0) :=
      by simpa using (continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)
        |>.const_mul l |>.tendsto
    exact ht.eventually (Iic_mem_nhds hk)
  filter_upwards [he hr c,he one_pos ((2*P)^(2*(n+1))),he one_pos ((2*Q)^(2*(n+1))),
    Ioo_mem_nhdsGT one_pos] with h ht h₁ h₂ hh U hu hz b' hb u hm s hs hsup x hx hx'
  have hl (y) (hy : y ∈ d.closed) (hi : Z d U h y ≤ 2*a) :=
    hf.small hD T ht (hz _ hy hi)
  rcases hf.large hD T (Real.sqrt_le_one.mpr hh.2.le) hx' with h|h
  · exact release hh.1 hP h (abs_nonneg _) h₁ hs (hp' _ hh.1 U hu
      (fun _ hy hi => (hl _ hy hi).1) _ hb _ hm _ hs hsup _ hx)
  exact release hh.1 hQ h (abs_nonneg _) h₂ hs (hq' _ hh.1 U hu
    (fun _ hy hi => (hl _ hy hi).2) _ hb _ hm _ hs hsup _ hx)

end Corner.Locality
