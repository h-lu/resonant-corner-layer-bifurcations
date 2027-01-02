module
public import Resonant.PulseCover.Result

@[expose] public noncomputable section
namespace Corner.RingGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}

lemma spectral_distance (A : Resolution B h f) (hw : pair B w w = 1)
    (he : Acts h A.base w (b • w + q)) (hr : 0 < r)
    (hd : ‖emb B q‖ < r) : ∃ j, |A.val j - b| < r := by
  by_contra! hn
  have hu : r^2 * ‖emb B w‖^2 ≤ ‖emb B q‖^2 := by
    refine hasSum_le (fun j => ?_) ((A.sum_sq w).mul_left (r^2)) (A.sum_sq q)
    have hv := A.diagonal he j
    rw [map_add,map_smul,smul_eq_mul,add_comm,← eq_sub_iff_add_eq,← sub_mul] at hv
    rw [hv,mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ hr.le (hn j) 2).trans_eq (sq_abs _)) (sq_nonneg _)
  rw [pair_one hw,one_pow,mul_one] at hu
  exact (sq_lt_sq₀ (norm_nonneg _) hr.le |>.mpr hd).not_ge hu

lemma estimate (ht : At B V h) (hg : ∀ j, j ≠ i → 3/2*r ≤ |level B V j h|)
    (hw : pair B w w = 1) (he : Acts h ht.spectrum.base w (b • w + q))
    (hb : |b| ≤ 5/4*r) (hd : ‖emb B q‖ < r/4) :
    |level B V i h - b| ≤ ‖emb B q‖ := by
  by_contra! hn
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hn hd)
  obtain ⟨j,hj⟩ := spectral_distance ht.spectrum hw he ((norm_nonneg _).trans_lt hs) hs
  have hj' : |level B V j h - b| < s := by rw [ht.level]; exact hj
  rcases eq_or_ne j i with rfl|hne
  · exact (lt_min_iff.mp hs').1.not_ge hj'.le
  · linarith only [hg _ hne,abs_sub_abs_le_abs_sub (level B V j h) b,hb,hj',(lt_min_iff.mp hs').2]



/-- Small changes to the reference outside the central tube. -/
structure Remote (d : Data N) (D : Set (E N)) (h : ℝ) (f g : Field N) : Prop where
  reg : ClassicalField d g
  size : SupLE d (g - f) (h^2)
  agree : EqOn g f (coreTube d D h)

def change (B : Base N) (f g : Field N) := sample B g - sample B f

def error (B : Base N) (h : ℝ) (f g ψ : Field N) :=
  -(2:ℝ) • (h⁻¹ • change B f g * sample B ψ)

lemma action (ht : At B V h) (hg : ClassicalField B.d g) (hm : Mode B.d h g b ψ) :
    Acts h ht.spectrum.base (sample B ψ)
      (b • sample B ψ + error B h (V h) g ψ) := by
  have he : sample B g = ht.spectrum.base + h • (h⁻¹ • change B (V h) g) := by
    rw [base_sample,smul_inv_smul₀ ht.pos.ne',change,add_sub_cancel]
  have ha := sample_acts B ht.pos hg hm
  rw [he] at ha
  rw [error,neg_smul,← sub_eq_add_neg]
  exact ha.unshift

lemma Remote.delta (ht : At B V h) (hg : Remote B.d D h (V h) g) :
    Realizes B (g - V h) (change B (V h) g) :=
  (read_sample B (classical_cont hg.reg)).sub (read_sample B (classical_cont ht.field))

lemma Remote.norm (ht : At B V h) (hg : Remote B.d D h (V h) g) :
    ‖change B (V h) g‖ ≤ h^2 := by
  apply (ContinuousMap.norm_le _ (sq_nonneg _)).mpr
  intro z
  rw [← hg.delta ht z,Real.norm_eq_abs]
  exact hg.size _ z.2


end Corner.RingGap
