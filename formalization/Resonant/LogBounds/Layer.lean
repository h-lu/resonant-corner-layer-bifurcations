module
public import Resonant.Reference.Sampling
public import Resonant.Reference.Tube
public import Resonant.Reference.LogCalc

@[expose] public noncomputable section
namespace Corner.LogBounds
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff RealInnerProductSpace
open RefBuild NormalODE Outside Physical
variable {N : ℕ} {d : Data N} {x y z n : E N} {K O D : Set (E N)}
    {v : Normal} {U : Family N} {Y : E N → Line}
    {χ : Line} {h r s b : ℝ}


def layer (V : Line) (r c : ℝ) : Line := fun h => h * c * V (r/h)
def liftD (Y : E N → Line) := Y - time (E N) * rd Y 1

lemma liftD_bound (ho : IsOpen O) (hy : Both O 1 Y) : Both O 1 (liftD Y) := by
  have he : Both O 1 (time (E N)) := fun _ hσ => time_bound ho hσ
  have ht := he.mul (hy.line 1) ho
  rw [Nat.cast_one,sub_self,add_zero] at ht
  exact hy.minus ht ho

lemma layer_reg {V : Line} (hv : ContDiff ℝ ∞ V) (hh : 0 < h) (r c : ℝ) :
    ContDiffAt ℝ ∞ (layer V r c) h :=
  (contDiffAt_id.mul contDiffAt_const).mul (hv.contDiffAt.comp
    (f := fun t => r / t) h (contDiffAt_const.div contDiffAt_id hh.ne'))

lemma layer_log (ho : IsOpen O) (hy : Both O 1 Y) (i : ℕ) :
    ∃ Z, Both O 1 Z ∧ ∀ y ∈ O, ∀ r c h : ℝ, 0 < h →
      logD i (layer (Y y) r c) h = layer (Z y) r c h := by
  induction i generalizing Y with
  | zero => exact ⟨Y,hy,by simp [logD]⟩
  | succ i ih =>
    obtain ⟨Z,hz,he⟩ := ih (liftD_bound ho hy)
    refine ⟨Z,hz,fun y hx r c h hh => ?_⟩
    have hf := hy.reg.slice hx
    refine (log_step hh i (fun _ ht => (layer_reg hf ht r c).differentiableAt (by simp))
      ?_).trans (he y hx r c h hh)
    intro t ht
    have hd := (hasDerivAt_const t r).div (hasDerivAt_id' t) ht.ne'
    have hu := ((hasDerivAt_id' t).mul_const c).mul
      ((hf.differentiable (by simp) _).hasDerivAt.comp t hd)
    refine (congrArg (t * ·) hu.deriv).trans ?_
    simp only [layer,liftD,rd,Pi.sub_apply,Pi.mul_apply,time,iteratedDeriv_one,
      Function.comp_apply,Pi.div_apply]
    field_simp
    ring

lemma layer_bound (ho : IsOpen O) (hk : K ⊆ O) (hc : IsCompact K) (hy : Both O 1 Y) (i : ℕ) :
    ∃ C > 0, ∀ y ∈ K, ∀ r c h : ℝ, 0 < h →
      |logD i (layer (Y y) r c) h| ≤ |c| * C * (h+|r|) := by
  obtain ⟨Z,hz,he⟩ := layer_log ho hy i
  obtain ⟨C,hC,hb⟩ := hz.bound.weight hk hc
  refine ⟨C,hC,fun y hx r c h hh => ?_⟩
  rw [he y (hk hx) r c h hh,layer,abs_mul,abs_mul,abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_left (hb y hx (r/h)) (by positivity)).trans (le_of_eq ?_)
  rw [zpow_one,abs_div,abs_of_pos hh]
  field_simp
end Corner.LogBounds
