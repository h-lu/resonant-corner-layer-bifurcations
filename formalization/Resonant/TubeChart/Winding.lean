module
public import Resonant.TubeChart.Spin

@[expose] public noncomputable section
namespace Corner.TubeChart
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}


lemma spin_inj {u v : E 2} (hu : 0 < u 0) (hv : 0 < v 0)
    (hφ : φ ∈ Ico 0 period) (hθ : θ ∈ Ico 0 period)
    (he : spin φ u = spin θ v) : u = v ∧ φ = θ := by
  have hz : u 1 = v 1 := congrArg (fun w : E 3 => w 2) he
  have hh : ⟪u,u⟫ = ⟪v,v⟫ := by rw [← spin_inner φ,he,spin_inner]
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct] at hh
  simp [dotProduct,Fin.sum_univ_two,hz] at hh
  have ha : u 0 = v 0 := (sq_eq_sq₀ hu.le hv.le).mp (by simpa only [sq] using hh)
  have h : u = v := by ext i; fin_cases i; exact ha; exact hz
  subst v
  have hc := mul_left_cancel₀ hu.ne' (show u 0 * Real.cos φ = u 0 * Real.cos θ from
    congrArg (fun w : E 3 => w 0) he)
  have hs := mul_left_cancel₀ hu.ne' (show u 0 * Real.sin φ = u 0 * Real.sin θ from
    congrArg (fun w : E 3 => w 1) he)
  have hl : -period < φ - θ := by linarith [hφ.1,hθ.2]
  have hr : φ - θ < period := by linarith [hθ.1,hφ.2]
  refine ⟨rfl,sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt hl hr).mp ?_)⟩
  rw [Real.cos_sub,hc,hs,← sq,← sq,Real.cos_sq_add_sin_sq]

namespace Revolved
variable (H : Revolved f ρ M)
include H

lemma at_zero (x φ) : rev M x φ = spin φ (M.γ x) := by
  rw [rev,H.major,spin_apply]

lemma place (g : Placement) (x φ) : Placed M g x φ = g (spin φ (M.γ x)) :=
  congrArg g (H.at_zero x φ)

lemma image_eq (g : Placement) : image (Placed M g) = torus f ρ g := by
  ext z
  constructor
  · rintro ⟨⟨x,φ⟩,rfl⟩
    obtain ⟨t,he,_⟩ := H.source x
    refine ⟨t,φ,?_⟩
    simp [Function.uncurry,H.place,he,spin_apply,revPoint]
  · rintro ⟨t,φ,rfl⟩
    obtain ⟨x,hx⟩ := H.onto t
    exact ⟨(x,φ),by simp [Function.uncurry,H.place,hx,spin_apply,revPoint]⟩

lemma periodic (g : Placement) : Repeat (Function.uncurry (Placed M g)) := by
  constructor
  · intro φ x
    simp only [Function.uncurry,H.place,H.gp x]
  · intro x φ
    simp only [Function.uncurry,H.place,spin_period _ φ]

lemma distinct (hx : x ∈ Ico 0 period) (hy : y ∈ Ico 0 period)
    (hφ : φ ∈ Ico 0 period) (hθ : θ ∈ Ico 0 period)
    (he : Placed M g x φ = Placed M g y θ) : x = y ∧ φ = θ := by
  rw [H.place,H.place] at he
  obtain ⟨hw,hv⟩ := spin_inj ((H.major x) ▸ H.pos x) ((H.major y) ▸ H.pos y)
    hφ hθ (g.injective he)
  exact ⟨H.unique hx hy hw,hv⟩
end Revolved


end Corner.TubeChart
