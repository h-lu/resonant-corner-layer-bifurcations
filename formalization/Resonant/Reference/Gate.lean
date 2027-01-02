module
public import Resonant.Reference.Wall
public import Resonant.Reference.Exterior

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}
variable {L : ℝ} {f g : Family N}
open Outside Physical
variable {η χ : Line} {T : Collar d} {z n' : E N}

structure Gate (η : Line) (a b : ℝ) : Prop where
  reg : ContDiff ℝ ∞ η
  tight : a < b
  lo : ∀ t, 0 ≤ η t
  hi : ∀ t, η t ≤ 1
  on : ∀ t, |t| ≤ a → η t = 1
  out : ∀ t, b ≤ |t| → η t = 0

lemma gate_exists (ha : 0 < a) (hb : a < b) : ∃ η, Gate η a b := by
  let η : ContDiffBump (0:ℝ) := ⟨a,b,ha,hb⟩
  refine ⟨η,η.contDiff,hb,fun _ => η.nonneg,fun _ => η.le_one,fun t ht => ?_,fun t ht => ?_⟩
  · exact η.one_of_mem_closedBall (by rw [mem_closedBall,Real.dist_eq,sub_zero]; exact ht)
  exact η.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact ht)

lemma cut_exists (hb : 0 < b) : ∃ χ, Cut χ b := by
  let η : ContDiffBump (0:ℝ) := ⟨b/4,b/2,by positivity,by linarith⟩
  refine ⟨η,hb,η.contDiff,?_,?_⟩
  · filter_upwards [closedBall_mem_nhds (0:ℝ) (show 0 < b/4 by positivity)] with t ht
    exact η.one_of_mem_closedBall ht
  rw [η.tsupport_eq]
  intro t ht
  rw [mem_closedBall,Real.dist_eq,sub_zero] at ht
  exact abs_lt.mp ((show |t| ≤ b/2 from ht).trans_lt (by linarith))

lemma cut_off (hc : Cut χ b) (hs : b ≤ |s|) : χ s = 0 := by
  by_contra hn
  have h := hc.2.2.2 (subset_tsupport χ (show s ∈ Function.support χ from hn))
  exact hs.not_gt (abs_lt.mpr h)

lemma wall_off (hd : Geometry d) (hx : x ∈ frontier d.Ω) : x ∈ off d := by
  rw [hd.isOpen.frontier_eq] at hx
  exact ⟨hx.1,fun h => hx.2 (hd.surface_subset ⟨hx.1,h⟩)⟩

lemma normal_length (hd : Geometry d) (hx : x ∈ frontier d.Ω)
    (hn : Outward d.Ω x n') : ‖n'‖ = 1 := by
  simpa [inward_eq hd hx hn] using inward_norm hd hx

def rate (d : Data N) (x : E N) := Real.sqrt (2 * |d.q x|)

lemma rate_sq (d : Data N) (x : E N) : rate d x ^ 2 = 2 * |d.q x| :=
  Real.sq_sqrt (by positivity)

lemma rate_pos (hd : Geometry d) : Positive (off d) (rate d) := by
  have hh : ∀ x ∈ off d, 0 < 2 * |d.q x| := fun _ hx => mul_pos two_pos (abs_pos.mpr hx.2)
  have ht : Smooth (off d) d.q := fun _ hx => hd.gap_smooth _ hx.1
  refine ⟨?_,fun _ hx => Real.sqrt_pos.mpr (hh _ hx)⟩
  exact fun _ hx => (contDiffAt_const.mul (off_abs ht (fun _ h => h.2) _ hx)).sqrt (hh _ hx).ne'

def phase (d : Data N) (η : Line) (x : E N) :=
  η (depth d x) * (rate d x * depth d x) + (1 - η (depth d x))

lemma phase_eq (hd : Geometry d) (hη : Gate η b c) (hx : bdryDist d x < b) :
    phase d η =ᶠ[𝓝 x] rate d * depth d := by
  filter_upwards [(continuous_infDist_pt (frontier d.Ω)).continuousAt.eventually
    (gt_mem_nhds hx)] with y hy
  rw [phase,hη.on _ ((foot_ray hd y).2.trans_le (le_of_lt hy)),one_mul,
    sub_self,add_zero,Pi.mul_apply]

lemma phase_flat (hd : Geometry d) (hη : Gate η b c) (hx : c < bdryDist d x) :
    phase d η =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [(continuous_infDist_pt (frontier d.Ω)).continuousAt.eventually
    (lt_mem_nhds hx)] with y hy
  rw [phase,hη.out _ ((le_of_lt hy).trans (foot_ray hd y).2.ge),zero_mul,sub_zero,zero_add]

lemma Wall.phase_regular (hw : Wall d a) (hd : Geometry d) (hη : Gate η b c) (hc : c < a) :
    Smooth (off d) (phase d η) := by
  intro x hx
  rcases lt_or_ge c (bdryDist d x) with h|h
  · exact contDiffAt_const.congr_of_eventuallyEq (phase_flat hd hη h)
  have hr : ContDiffAt ℝ ∞ (depth d) x := (hw.regular hd (h.trans_lt hc)).1.snd
  have ht := hη.reg.contDiffAt.comp x hr
  exact (ht.mul (((rate_pos hd).1 _ hx).mul hr)).add (contDiffAt_const.sub ht)


lemma Wall.phase_pos (hw : Wall d a) (hd : Geometry d) (hη : Gate η b c)
    (hc : c < a) (hx : x ∈ off d) (hi : x ∈ d.Ω) : 0 < phase d η x := by
  rcases lt_or_ge c (bdryDist d x) with h|h
  · rw [(phase_flat hd hη h).eq_of_nhds]; exact one_pos
  have hr := (hw.positive hd (h.trans_lt hc)).mp hi
  have hf := mul_pos ((rate_pos hd).2 _ hx) hr
  unfold phase
  rcases (hη.hi (depth d x)).lt_or_eq with he|he
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (hη.lo _) hf.le) (sub_pos.mpr he)
  simpa [he]

lemma phase_wall (hd : Geometry d) (hη : Gate η b c) (hb : 0 < b) (hx : x ∈ frontier d.Ω) :
    phase d η x = 0 := by
  have he : depth d x = 0 := congrArg Prod.snd (coords_base hd hx)
  rw [(phase_eq hd hη (x := x) (by rwa [bdryDist,infDist_zero_of_mem hx])).eq_of_nhds,
    Pi.mul_apply,he,mul_zero]

lemma closed_cases (hd : Geometry d) (hx : x ∈ d.closed) :
    x ∈ d.Ω ∨ x ∈ frontier d.Ω := by
  rw [hd.isOpen.frontier_eq]
  exact or_iff_not_imp_left.mpr fun h => ⟨hx,h⟩

end Corner.RefBuild
