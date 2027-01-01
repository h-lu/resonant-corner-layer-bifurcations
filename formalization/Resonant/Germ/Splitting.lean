module
public import Resonant.Germ.FactorAt
public import Corner.Variation

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
variable {f : E × ℝ → ℝ} {s r m a : ℝ} {p : E} {g : E → ℝ}
  {F : ℝ → ℂ → ℂ} {M S : Line} {t : ℝ}

lemma difference {μ D Q : ℂ → ℂ} (hr : 0 < r)
    (he : ∀ z, ‖z‖ < r → μ z = 2*z*D (z^2) + z^2*Q (z^2))
    (ha : (a:ℂ) * D (-(m:ℂ)) ^ 2 = 1) (h₀ : |m| < r^2/2) (hm : m < 0) :
    let y : ℂ := Real.sqrt (-m)
    (μ y - μ (-y))^2 = ((-16*m/a : ℝ) : ℂ) := by
  let y : ℂ := Real.sqrt (-m)
  have hy : y^2 = -(m:ℂ) := by
    rw [show y = Complex.ofReal (Real.sqrt (-m)) from rfl,← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith),Complex.ofReal_neg]
  have hh : ‖y‖ < r := by
    apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
    rw [← norm_pow,hy]
    simpa using h₀.trans (half_lt_self (sq_pos_of_pos hr))
  have hh' : μ y - μ (-y) = 4*y*D (-(m:ℂ)) := by
    rw [he _ hh,he _ (by simpa using hh),neg_sq,hy]
    ring
  change (μ y - μ (-y))^2 = _
  rw [hh',mul_pow,mul_pow,hy]
  push_cast
  have hs : (a:ℂ) ≠ 0 := left_ne_zero_of_mul (by rw [ha]; norm_num)
  apply (eq_div_iff hs).mpr
  linear_combination -16 * (m:ℂ) * ha

namespace Expansion
variable (e : Expansion f)

lemma splitScale (hs : 0 < s) (hr : r ≤ s*e.r) (hr' : 0 < r)
    (he : F t = e.extended p s) (hz : e.level p 0 = 0)
    (hm : M t = s^2 * g p) (h₀ : |M t| < r^2/2) (hp : 0 < e.factor g p)
    (hS : S t = e.scale g p) (hreg : ContDiffAt ℝ ∞ S t) : SplitScale F M S t r := by
  obtain ⟨hd,ha⟩ := e.scale_at hp hs hr hr' hm h₀
  rw [← hS] at ha
  have hsplit : ∀ z, ‖z‖ < r → F t z = 2*z*e.D p s (z^2) + z^2*e.Q p s (z^2) :=
    fun z h => by rw [he]; exact e.split_at hz hs hr h
  exact ⟨hreg,hS ▸ e.scale_pos hp,h₀,e.D p s,e.Q p s,fun _ h => e.quotients_at p hs hr hr' h,
    hsplit,hd,ha,difference hr' hsplit ha h₀⟩

lemma diskAt (hs : 0 < s) (hr : r ≤ s*e.r)
    (he : F t = e.extended p s) (hz : e.level p 0 = 0) (hm : ContDiffAt ℝ ∞ M t)
    (hreg : ∀ z, ‖z‖ < r → ContDiffAt ℝ ∞ (Function.uncurry F) (t,z)) :
    DiskAt F M t r := by
  refine ⟨hm,by rw [he]; exact e.extended_zero hz,?_⟩
  intro z h
  obtain ⟨ha,hb⟩ := e.extended_hol p hs hr h
  rw [← he] at ha hb
  exact ⟨ha,(hreg z h).comp (f := fun y => (y,z)) t
    (contDiffAt_id.prodMk contDiffAt_const),hb⟩
end Expansion

end Corner.Germ
