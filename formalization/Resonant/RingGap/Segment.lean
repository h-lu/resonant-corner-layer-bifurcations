module
public import Resonant.RingGap.Confinement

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

def segment (V F : Family N) (s : ℝ) := V + s • (F - V)

lemma start (V F : Family N) : segment V F 0 = V := by simp [segment]

lemma finish (V F : Family N) : segment V F 1 = F := by
  simp [segment]

lemma at_seg (hv : At B V h) (hf : At B F h) (s : ℝ) :
    At B (segment V F s) h := by
  refine ⟨hv.pos,plus_field hv.field (smul_field (sub_classical hf.field hv.field) s),?_⟩
  exact fun x hx => (hv.smooth x hx).add
    (((hf.smooth x hx).sub (hv.smooth x hx)).const_smul s)

lemma Remote.segment_at (hv : At B V h) (hf : At B F h)
    (hr : Remote B.d D h (V h) (F h)) (hs : s ∈ Icc (0:ℝ) 1) :
    Remote B.d D h (V h) (segment V F s h) := by
  refine ⟨(at_seg hv hf s).field,fun x hx => ?_,fun x hx => ?_⟩
  · simp only [segment,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,add_sub_cancel_left,
      abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hr.size x hx)
  · simp [segment,hr.agree hx]

lemma segment_level (hv : At B V h) (hf : At B F h) (j : ℕ) :
    Continuous (fun s => level B (segment V F s) j h) := by
  let z := fun s : ℝ => sample B (V h) + s • change B (V h) (F h)
  have he (s : ℝ) : (at_seg hv hf s).spectrum.base = z s := by
    apply ContinuousMap.ext
    intro x
    rw [← (at_seg hv hf s).spectrum.base_eq]
    exact ((read_sample B (classical_cont hv.field)).add
      (((read_sample B (classical_cont hf.field)).sub
        (read_sample B (classical_cont hv.field))).smul s)) x
  have hc : Continuous (fun s => pot (h^3) (z s)) := by
    unfold pot z
    fun_prop
  have ht : Continuous (fun s => reduced B (segment V F s) j h) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hc.continuousAt (x := s)) _ hε] with t hh
    rw [Real.dist_eq,reduced,reduced,(at_seg hv hf t).level,(at_seg hv hf s).level]
    exact (minmax_dist (at_seg hv hf t).spectrum.spec (at_seg hv hf s).spectrum.spec
      (at_seg hv hf t).spectrum.base_eq (at_seg hv hf s).spectrum.base_eq j).trans_lt
        (by rwa [he,he])
  exact (continuous_const.mul ht).congr (fun _ => (level_eq ..).symm)


end Corner.RingGap
