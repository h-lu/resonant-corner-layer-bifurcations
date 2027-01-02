module
public import Corner.FormDomains

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}


abbrev circleMeasure := (volume : Measure ℝ).restrict (Ico 0 period)
abbrev H := Lp ℂ 2 meridianMeasure

lemma positive : 0 < period := mul_pos (by norm_num) Real.pi_pos

instance : SigmaFinite meridianMeasure := by unfold meridianMeasure; infer_instance

lemma period_ne : (period:ℂ) ≠ 0 := by exact_mod_cast positive.ne'

def rep (f : Wave) : H :=
  if h : WaveL2 f then MemLp.toLp _ h else 0

def Rep (y : H) (f : Wave) := (⇑y) =ᵐ[meridianMeasure] Function.uncurry f

variable {y y' w₀ : H}

lemma read (hf : WaveL2 f) : Rep (rep f) f := by
  rw [rep,dite_eq_left hf]
  exact MemLp.coeFn_toLp _

lemma Rep.mem (hy : Rep y f) : WaveL2 f := (Lp.memLp _).ae_eq hy

lemma Rep.val (hy : Rep y f) : y = rep f := Lp.ext (hy.trans (read hy.mem).symm)

lemma Rep.unique (hf : Rep y f) (hg : Rep y g) : WaveEqual f g := hf.symm.trans hg

lemma Rep.eq (hf : Rep y f) (hg : Rep y' f) : y = y' := hf.val.trans hg.val.symm

lemma Rep.congr (hf : Rep y f) (he : WaveEqual f g) : Rep y g := hf.trans he

def view (y : H) : Wave := Function.curry (⇑y)
lemma Rep.view (y : H) : Rep y (Meridian.view y) := EventuallyEq.rfl

lemma Rep.zero : Rep 0 0 := Lp.coeFn_zero ..

lemma Rep.add (hf : Rep y f) (hg : Rep y' g) : Rep (y+y') (f+g) :=
  (Lp.coeFn_add ..).trans (EventuallyEq.add hf hg)

lemma Rep.sub (hf : Rep y f) (hg : Rep y' g) : Rep (y-y') (f-g) :=
  (Lp.coeFn_sub ..).trans (EventuallyEq.sub hf hg)

lemma Rep.smul (hf : Rep y f) (s : ℂ) : Rep (s • y) (s • f) :=
  (Lp.coeFn_smul ..).trans (hf.const_smul _)

lemma Rep.neg (hf : Rep y f) : Rep (-y) (-f) := (Lp.coeFn_neg ..).trans (EventuallyEq.neg hf)


end Corner.Meridian
