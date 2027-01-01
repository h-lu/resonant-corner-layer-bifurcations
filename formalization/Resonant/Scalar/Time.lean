module
public import Resonant.Scalar.Domain

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


def analyticFamily (P : ℝ → Param A) (S : ℝ → ℝ) (t : ℝ) := hol (P t) (S t)
def minimum (P : ℝ → Param A) (S : ℝ → ℝ) (t : ℝ) := (form A).bottom (P t) (S t)
def scaleFamily (P : ℝ → Param A) (t : ℝ) := scale (P t)
def realFamily (P : ℝ → Param A) (S : ℝ → ℝ) (t : ℝ) := mu (P t) (S t)

variable {P : ℝ → Param A} {S : ℝ → ℝ} {t a u l r : ℝ}
  {z : ℂ} (hp : ContDiffAt ℝ ∞ P t) (hs : ContDiffAt ℝ ∞ S t)
  (h : Domain (P t) a (S t) u l r)
include hp hs h

lemma Domain.smooth (hz : ‖z‖ ≤ r) :
    ContDiffAt ℝ ∞ (Function.uncurry (analyticFamily P S)) (t,z) := by
  have h₁ : ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => (S w.1:ℂ)) (t,z) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hs.comp _ contDiffAt_fst)
  let T := fun w : ℝ × ℂ => (P w.1,w.2/(S w.1:ℂ))
  have ht : ContDiffAt ℝ ∞ T (t,z) := by
    simp only [T,div_eq_mul_inv]
    exact (hp.comp _ contDiffAt_fst).prodMk
      (contDiffAt_snd.mul (h₁.inv (Complex.ofReal_ne_zero.mpr h.vertical.ne')))
  have hc : ContDiffAt ℝ ∞ (Function.uncurry (series A).level) (T (t,z)) :=
    ContDiffAt.of_le (h.disk z hz) le_top
  exact h₁.mul (hc.comp (t,z) ht)

lemma Domain.smooth_min : ContDiffAt ℝ ∞ (minimum P S) t :=
  (hs.pow 2).mul ((h.center.value.of_le le_top).comp t hp)

omit hs in
lemma Domain.smooth_scale : ContDiffAt ℝ ∞ (scaleFamily P) t :=
  (h.center.reg.of_le le_top).comp t hp

lemma Domain.diskAt :
    Corner.DiskAt (analyticFamily P S) (minimum P S) t r :=
  (series A).diskAt h.vertical h.inside.le rfl h.center.zero (h.smooth_min hp hs)
    (fun _ hz => h.smooth hp hs hz.le)

omit hs in
lemma Domain.splitScale :
    SplitScale (analyticFamily P S) (minimum P S) (scaleFamily P) t r :=
  (series A).splitScale h.vertical h.inside.le h.radius rfl h.center.zero
    (g := (form A).value) rfl h.bound h.center.factor rfl (h.smooth_scale hp)

omit hs in
lemma Domain.separation (hm : minimum P S t < 0) :
    let y := Real.sqrt (-minimum P S t)
    (realFamily P S t y - realFamily P S t (-y))^2 =
      -16 * (minimum P S t / scaleFamily P t) := by
  have hh := h.splitScale hp
  obtain ⟨_,_,h₀,_,_,_,_,_,_,he⟩ := hh
  let y := Real.sqrt (-minimum P S t)
  have hy : |y| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg _) h.radius.le).mp
    rw [sq_abs,show y = Real.sqrt (-minimum P S t) from rfl,Real.sq_sqrt (by linarith)]
    linarith [neg_le_abs (minimum P S t),sq_nonneg r]
  have h₁ : analyticFamily P S t y = (realFamily P S t y : ℂ) :=
    (h.line y hy).real_level
  have h₂ : analyticFamily P S t (-y:ℝ) = (realFamily P S t (-y) : ℂ) :=
    (h.line (-y) (by rwa [abs_neg])).real_level
  have hk := he hm
  rw [Complex.ofReal_neg] at h₂
  change (analyticFamily P S t y - analyticFamily P S t (-↑y))^2 = _ at hk
  rw [h₁,h₂,← Complex.ofReal_sub,← Complex.ofReal_pow] at hk
  exact (Complex.ofReal_injective hk).trans (mul_div_assoc ..)

end Corner.ScalarModel
