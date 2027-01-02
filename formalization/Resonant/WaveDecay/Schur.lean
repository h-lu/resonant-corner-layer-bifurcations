module
public import Resonant.WaveDecay.Envelope

@[expose] public noncomputable section
namespace Corner.WaveDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}
open PathCalc (Arc path primitive post)
open WavePhase (Phase Chord linear)
open Virial (divergence)
open Physical (standard)
variable {F : Phase A} {b : Chord n} {u : E n × E n} {k : ℕ} {θ : ℝ}
variable {a : Param n} {f g : E n → ℝ} {X : E n → E n}
variable {H : Region F r}

variable {K : Set (E n)}

def major (h : ℝ) (f : E n → ℝ) (u : E n × E n) := f u.1 ^ 2 * scale h u

lemma major_cont (hf : ContinuousOn f K) (hh : 0 < h) :
    ContinuousOn (major h f) (K ×ˢ K) :=
  ((hf.comp (show ContinuousOn Prod.fst (K ×ˢ K) from continuousOn_fst) (fun _ hu => hu.1)).pow 2).mul (scale_cont hh).continuousOn

lemma flip {G : E n × E n → ℝ} (hg : IntegrableOn G (K ×ˢ K)) :
    (∫ z in K ×ˢ K, G z.swap) = ∫ z in K ×ˢ K, G z := by
  have hi : Integrable G ((volume.restrict K).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]; exact hg
  rw [← show (volume.restrict K).prod (volume.restrict K) = volume.restrict (K ×ˢ K)
    from Measure.prod_restrict _ _]
  exact integral_prod_swap G

lemma bound (hk : IsCompact K) (hf : ContinuousOn f K) (hh : 0 < h) :
    (∫ u in K ×ˢ K, major h f u) ≤ (h^n * mass n) * ∫ x in K, (f x)^2 := by
  have hi : IntegrableOn (major h f) (K ×ˢ K) := (major_cont hf hh).integrableOn_compact (hk.prod hk)
  erw [setIntegral_prod _ hi,← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_)
    (((hf.pow 2).integrableOn_compact hk).const_mul _) ?_
  · apply integral_nonneg
    intro y
    dsimp [major,scale,envelope]
    positivity
  filter_upwards with x
  dsimp only [major]
  rw [integral_const_mul,mul_comm (h^n * mass n)]
  exact mul_le_mul_of_nonneg_left (side hh x K) (sq_nonneg _)

lemma schur (hk : IsCompact K) (hf : ContinuousOn f K) (hh : 0 < h)
    {G : E n × E n → ℝ} (hc : 0 ≤ C)
    (hg : ∀ u ∈ K ×ˢ K, |G u| ≤ C * scale h u) :
    |∫ u in K ×ˢ K, f u.1 * f u.2 * G u| ≤
      C * ((h^n * mass n) * ∫ x in K, (f x)^2) := by
  have hi : IntegrableOn (major h f) (K ×ˢ K) := (major_cont hf hh).integrableOn_compact (hk.prod hk)
  have hj : IntegrableOn (fun u => major h f u.swap) (K ×ˢ K) :=
    ((major_cont hf hh).comp (show ContinuousOn Prod.swap (K ×ˢ K) from continuous_swap.continuousOn)
      (fun _ hu => ⟨hu.2,hu.1⟩)).integrableOn_compact (hk.prod hk)
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ((hi.add hj).const_mul (C/2)) ?_).trans ?_)
  · filter_upwards [ae_restrict_mem (hk.prod hk).measurableSet] with u hu
    change |f u.1 * f u.2 * G u| ≤ C/2*(major h f u+major h f u.swap)
    rw [abs_mul,abs_mul]
    refine (mul_le_mul_of_nonneg_left (hg _ hu) (by positivity)).trans ?_
    have he : scale h u.swap = scale h u := by simp [scale,norm_sub_rev]
    unfold major
    rw [he]
    have hs : 0 ≤ scale h u := by unfold scale envelope; positivity
    have hl := mul_nonneg (sq_nonneg (|f u.1|-|f u.2|)) (mul_nonneg hc hs)
    rw [sub_sq,sq_abs,sq_abs] at hl
    dsimp only [Prod.fst_swap]
    linarith only [hl]
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hj,flip hi]
  linarith only [mul_le_mul_of_nonneg_left (bound hk hf hh) hc]

end Corner.WaveDecay
