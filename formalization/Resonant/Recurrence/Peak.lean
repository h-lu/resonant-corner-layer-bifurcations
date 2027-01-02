module
public import Resonant.Recurrence.Radii

@[expose] public noncomputable section
namespace Corner.Recurrence
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B : Base N} {x y : E N} {D : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b c k h r s t R C ε L A : ℝ} {u v w z : X B} {H : ℕ → ℝ}
  {v₀ : Normal} {U V : Family N} {σ : Bool}
  {ι : Type} {l : Filter ι}


lemma peak_algebra {w g m e : ℝ} (hh : 0 < h) (hm : h^2 ≤ m) (hg : |g| ≤ b)
    (he : |e| ≤ b) (hp : w * (m * (w-g) + h^2*e) ≤ 0) : |w| ≤ 2*b := by
  have hb := (abs_nonneg _).trans hg
  have hs := sq_pos_of_pos hh
  obtain ⟨hl,hu⟩ := abs_le.mp hg
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  apply abs_le.mpr
  constructor
  · by_contra! hn
    have hw : w-g < -b := by linarith
    have h' : m*(w-g)+h^2*e < 0 := by
      linarith only [mul_lt_mul_of_pos_left hw (hs.trans_le hm),
        mul_le_mul_of_nonneg_right hm hb,mul_le_mul_of_nonneg_left he₂ hs.le]
    exact (mul_pos_of_neg_of_neg (by linarith : w < 0) h').not_ge hp
  · by_contra! hn
    have hw : b < w-g := by linarith
    have h' : 0 < m*(w-g)+h^2*e := by
      linarith only [mul_lt_mul_of_pos_left hw (hs.trans_le hm),
        mul_le_mul_of_nonneg_right hm hb,mul_le_mul_of_nonneg_left he₁ hs.le]
    exact (mul_pos (by linarith : 0 < w) h').not_ge hp

lemma split (hd : Geometry (d.mean g)) (hs : Solves (d.mean g) h f)
    (hv : ClassicalField d (V h)) (hx : x ∈ d.closed) :
    h^3 * Lap (f-V h) x = (f x - g x + (V h x - p x)) * ((f-V h) x - (g-p) x) +
      h^2*residual (d.mean p) V h x := by
  have he := Zoom.solves_closed hd hs hx
  have hp := hs.1
  rw [residual,mul_div_cancel₀ _ (by positivity : h^2 ≠ 0),Lap,
    (hs.2.1.1 _ hx).laplacian_sub (hv.1 _ hx)]
  simp only [F,Data.mean,Lap,Pi.sub_apply] at he ⊢
  linarith only [he]

lemma peak (hd : Geometry (d.mean g)) (hs : Solves (d.mean g) h f)
    (hv : ClassicalField d (V h)) (hx : x ∈ d.closed)
    (hmax : ∀ y ∈ d.closed, |(f-V h) y| ≤ |(f-V h) x|)
    (hu : 0 ≤ f x - g x) (hw : h^2 ≤ V h x - p x) (hg : |(g-p) x| ≤ b)
    (he : |residual (d.mean p) V h x| ≤ b) : |(f-V h) x| ≤ 2*b := by
  have hm := Zoom.peak_product hd hx (Nonlinear.sub_classical hs.2.1 hv) hmax
  have h' := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs.1.le 3) hm
  rw [mul_left_comm,split (d := d) (p := p) hd hs hv hx] at h'
  exact peak_algebra hs.1 (hw.trans (le_add_of_nonneg_left hu)) hg he h'

lemma close (hd : Geometry (d.mean g)) (hs : Solves (d.mean g) h f)
    (hv : ClassicalField d (V h)) (hr : Prepared d D U p V M R h)
    (hh : h ≤ 1) (hg : SupLE d (g-p) (h^M)) (he : SupLE d (residual (d.mean p) V h) (h^M))
    (hc : ∀ x ∈ d.closed, x ∈ innerSet d D R → |(f x-g x)-(U h x-d.p x)| ≤ h^M)
    (ho : ∀ x ∈ d.closed, x ∉ innerSet d D R → 0 ≤ f x-g x) :
    SupLE d (f-V h) (3*h^M) := by
  have hf : ClassicalField d (f-V h) := Nonlinear.sub_classical (d := d) hs.2.1 hv
  intro y hy
  obtain ⟨x,hx,hmax⟩ := hd.compact.exists_isMaxOn ⟨y,hy⟩ (classical_cont hf).abs
  refine (show |(f-V h) y| ≤ |(f-V h) x| from hmax hy).trans ?_
  by_cases hx' : x ∈ innerSet d D R
  · have h₁ := abs_le.mp ((hr.inside _ hx hx').trans
      (pow_le_pow_of_le_one hs.1.le hh (Nat.le_succ _)))
    have h₂ := abs_le.mp (hg _ hx)
    have h₃ := abs_le.mp (hc _ hx hx')
    simp only [Pi.sub_apply] at h₂ ⊢
    exact abs_le.mpr (by constructor <;> linarith)
  have h₀ := peak (d := d) hd hs hv hx (fun _ h => hmax h) (ho _ hx hx')
    (hr.outside _ hx hx') (hg _ hx) (he _ hx)
  linarith [pow_nonneg hs.1.le M]

end Corner.Recurrence
