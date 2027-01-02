module
public import Resonant.Locality.Tail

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

def coreTube (d : Data N) (D : Set (E N)) (h : ℝ) := d.tube D (Icc (-Real.sqrt h) (Real.sqrt h))

lemma adjusted_bound (hA : Expansion v d D U A) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ d.surface, ∀ s, |h*s| ≤ Real.sqrt h →
      |jetError d U A (2*(n+2)) h y s| ≤ h^n ∧
      |adjusted d U A (2*(n+2)) h y s| ≤ 2*h^n := by
  filter_upwards [error_rate hA (n+1) 0 0,error_rate hA (n+1) 1 0,
    error_rate hA (n+1) 0 1,Ioo_mem_nhdsGT one_pos] with h hz ha hb hp y hy s hs
  have h₀ := hz _ hy _ hs
  have h₁ := ha _ hy _ hs
  have h₂ := hb _ hy _ hs
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one,iteratedDeriv_one] at h₀ h₁ h₂
  have hi := hp.1
  have hh := pow_le_pow_of_le_one hi.le hp.2.le (Nat.le_succ n)
  refine ⟨h₀.trans hh,?_⟩
  unfold adjusted logD
  rw [iteratedDeriv_one,two_mul (h^n)]
  refine (abs_sub ..).trans (add_le_add (h₁.trans hh) ?_)
  rw [abs_mul]
  exact (mul_le_mul (sqrt_bound hi hp.2.le hs).2 h₂ (abs_nonneg _) (by positivity)).trans_eq
    (by rw [pow_succ',inv_mul_cancel_left₀ hi.ne'])

lemma Linked.coreTube (p : Linked v d e D U V) (hv : Calibrated v) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ coreTube d D h, x ∈ d.closed → x ∈ e.closed →
      |Z d U h x - Z e V h x| ≤ h^n ∧ |Virial.drift d U h x - Virial.drift e V h x| ≤ h^n := by
  obtain ⟨A,hA⟩ := p.ref.2.2.2.1
  obtain ⟨B,hB⟩ := p.ref'.2.2.2.1
  filter_upwards [adjusted_bound hA (n+1),adjusted_bound hB (n+1),
    Virial.regular p.left p.ref.1,Virial.regular p.right p.ref'.1,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with h ha hb hu hw hh x hx hc hc'
  obtain ⟨y,hy,r,hr,rfl⟩ := hx
  let s := r / h
  have he : h*s = r := mul_div_cancel₀ _ hh.1.ne'
  rw [← he] at hc hc' ⊢
  have hs : |h*s| ≤ Real.sqrt h := he.symm ▸ abs_le.mpr hr
  obtain ⟨h₁,h₂⟩ := ha _ (p.label.1 hy) _ hs
  obtain ⟨h₃,h₄⟩ := hb _ (p.label'.1 hy) _ hs
  rw [p.cancel hv hA hB hy (2*(n+1+2)),p.drift hv hA hB hu hw hy hc hc' (2*(n+1+2))]
  have hp := hh.1
  have hi := mul_le_mul_of_nonneg_left (show 4*h ≤ 1 by linarith [hh.2]) (pow_nonneg hp.le n)
  exact ⟨(abs_sub ..).trans ((add_le_add h₁ h₃).trans (by rw [pow_succ]; linarith [mul_nonneg (pow_nonneg hp.le n) hp.le])),
    (abs_sub ..).trans ((add_le_add h₂ h₄).trans (by rw [pow_succ]; linarith))⟩
end Corner.Locality
