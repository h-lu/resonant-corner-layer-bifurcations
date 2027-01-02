module
public import Resonant.Germ.Ratio

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
variable {f : E × ℝ → ℝ}

def flip (z : E × ℝ) := (z.1,-z.2)

lemma flip_reg : ContDiff ℝ ω (flip (E := E)) := contDiff_fst.prodMk contDiff_snd.neg

omit [NormedSpace ℝ E] in
lemma flip_zero : flip (0:E × ℝ) = 0 := by simp [flip]

namespace Expansion
variable (e : Expansion f)

def chord (z : E × ℝ) := (e.ratio z + e.ratio (flip z)) / 2

lemma chord_reg : ContDiffAt ℝ ω e.chord 0 :=
  (e.ratio_reg.add (ContDiffAt.comp (g := e.ratio) 0
    (by rw [flip_zero]; exact e.ratio_reg) flip_reg.contDiffAt)).div_const _

lemma chord_one (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = t) : e.chord 0 = 1 := by
  have he : e.ratio 0 = 1 := e.slope.self_of_nhds.symm.trans (dx_id h)
  rw [chord,flip_zero,he]
  norm_num

lemma chord_eq : ∀ᶠ z in 𝓝 (0:E × ℝ), f z - f (flip z) = 2*z.2*e.chord z := by
  have ht : Tendsto (flip (E := E)) (𝓝 0) (𝓝 0) := by
    simpa only [flip_zero] using flip_reg.continuous.tendsto (0:E × ℝ)
  filter_upwards [e.decompose,ht.eventually e.decompose] with z h h'
  rw [h,h',chord]
  simp only [flip]
  ring
end Expansion

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E × ℝ → F}

lemma chord_bound (hg : ContDiffAt ℝ ω G 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:E × ℝ), ‖G z - G (flip z)‖ ≤ 2*|z.2| * C := by
  obtain ⟨K,t,ht,hk⟩ := (hg.of_le (show 1 ≤ (ω:ℕ∞ω) by simp)).exists_lipschitzOnWith
  have h : Tendsto (flip (E := E)) (𝓝 0) (𝓝 0) := by
    simpa only [flip_zero] using flip_reg.continuous.tendsto (0:E × ℝ)
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [ht,h.eventually (eventually_mem_set.mpr ht)] with z hz hz'
  rw [← dist_eq_norm]
  refine (hk.dist_le_mul _ hz _ hz').trans_eq ?_
  rw [dist_eq_norm,Prod.norm_def]
  simp [flip,← two_mul,mul_comm]

end Corner.Germ
