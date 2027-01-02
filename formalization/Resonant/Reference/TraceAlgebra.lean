module
public import Resonant.Reference.TraceWord

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y e : E N} {r h s t σ a b : ℝ} {i j k l n : ℕ}
variable {m : Mode} {F G : TraceFn N} {w u : ℝ → Line} {o : Letter N} {z : Coord N}

lemma TraceReg.add (hf : TraceReg d m F) (hg : TraceReg d m G) : TraceReg d m (F+G) := by
  filter_upwards [hf,hg] with _ hf hg _ hy _ hs
  exact (hf _ hy _ hs).add (hg _ hy _ hs)

lemma TraceReg.mul (hf : TraceReg d m F) (hg : TraceReg d m G) : TraceReg d m (F*G) := by
  filter_upwards [hf,hg] with _ hf hg _ hy _ hs
  exact (hf _ hy _ hs).mul (hg _ hy _ hs)

lemma TraceReg.step_eq (hf : TraceReg d m F) (G : TraceFn N) (o : Letter N)
    (he : ∀ z, 0 < z.1 → DifferentiableAt ℝ F z → stepD m o F z = G z) :
    TraceNear d m (stepD m o F) G := by
  filter_upwards [hf,small] with h hr hh y hy s hs
  filter_upwards [((hr _ hy _ hs).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
    continuousAt_fst.eventually (lt_mem_nhds hh.1)] with z hz ht
  exact he z ht (hz.differentiableAt one_ne_zero)

lemma TraceNear.symm (he : TraceNear d m F G) : TraceNear d m G F :=
  Eventually.mono he fun _ hh _ hy _ hs => (hh _ hy _ hs).symm

lemma step_add (hf : TraceReg d m F) (hg : TraceReg d m G) (o : Letter N) :
    TraceNear d m (stepD m o (F+G)) (stepD m o F + stepD m o G) := by
  filter_upwards [hf,hg] with h hf hg y hy s hs
  filter_upwards [((hf _ hy _ hs).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
    ((hg _ hy _ hs).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with z hf hg
  simp only [stepD,Pi.add_apply,fderiv_add (hf.differentiableAt one_ne_zero)
    (hg.differentiableAt one_ne_zero),add_apply]

lemma step_mul (hf : TraceReg d m F) (hg : TraceReg d m G) (o : Letter N) :
    TraceNear d m (stepD m o (F*G)) (stepD m o F * G + F * stepD m o G) := by
  filter_upwards [hf,hg] with h hf hg y hy s hs
  filter_upwards [((hf _ hy _ hs).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
    ((hg _ hy _ hs).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with z hf hg
  simp only [stepD,Pi.add_apply,Pi.mul_apply,fderiv_mul (hf.differentiableAt one_ne_zero)
    (hg.differentiableAt one_ne_zero),add_apply,smul_apply,
    smul_eq_mul]
  ring

lemma Run.add (hf : Run d m w n F) (hg : Run d m w n G) : Run d m w n (F+G) := by
  induction n generalizing F G with
  | zero =>
    obtain ⟨C,hC,hb⟩ := hf.size
    obtain ⟨D,hD,hc⟩ := hg.size
    refine ⟨hf.reg.add hg.reg,C+D,add_pos hC hD,?_⟩
    filter_upwards [hb,hc] with _ hf hg _ hy _ hs
    exact (abs_add_le _ _).trans ((add_le_add (hf _ hy _ hs) (hg _ hy _ hs)).trans_eq
      (add_mul ..).symm)
  | succ n ih =>
    exact ⟨ih hf.down hg.down,fun o =>
      (ih (hf.step o) (hg.step o)).congr (step_add hf.reg hg.reg o).symm⟩

lemma Run.mul (hf : Run d m w n F) (hg : Run d m u n G) : Run d m (w*u) n (F*G) := by
  induction n generalizing F G with
  | zero =>
    obtain ⟨C,hC,hb⟩ := hf.size
    obtain ⟨D,hD,hc⟩ := hg.size
    refine ⟨hf.reg.mul hg.reg,C*D,mul_pos hC hD,?_⟩
    filter_upwards [hb,hc] with _ hf hg _ hy _ hs
    simp only [Pi.mul_apply,abs_mul]
    exact (mul_le_mul (hf _ hy _ hs) (hg _ hy _ hs) (abs_nonneg _)
      (by positivity)).trans_eq (mul_mul_mul_comm ..)
  | succ n ih =>
    exact ⟨ih hf.down hg.down,fun o =>
      ((ih (hf.step o) hg.down).add (ih hf.down (hg.step o))).congr (step_mul hf.reg hg.reg o).symm⟩

def smaller (d : Data N) (m : Mode) (w u : ℝ → Line) :=
  ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s, valid d m h s → |w h s| ≤ C * |u h s|

lemma Run.relax (hf : Run d m w n F) (hw : smaller d m w u) : Run d m u n F := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C,hC,hb⟩ := hf.size
    obtain ⟨D,hD,hc⟩ := hw
    refine ⟨hf.reg,C*D,mul_pos hC hD,?_⟩
    filter_upwards [hb,hc] with _ hf hg _ hy _ hs
    exact (hf _ hy _ hs).trans ((mul_le_mul_of_nonneg_left (hg _ hs) hC.le).trans_eq
      (mul_assoc ..).symm)
  | succ n ih => exact ⟨ih hf.down,fun o => ih (hf.step o)⟩

end Corner.RefBuild
