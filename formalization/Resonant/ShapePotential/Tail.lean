module
public import Resonant.ShapePotential.Term

@[expose] public noncomputable section
namespace Corner.ShapePotential
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide ShapeSpeed

def total (B : Block v P) : ShapeOrder.Family := fun q p =>
  ShapeSum.full P B.profile B.θ B.α (q.1,q.2,p)

def rest (B : Block v P) : ShapeOrder.Family := fun q p =>
  total B q p - ∑ j ∈ Finset.range 3, ShapeCut.sumTerm P B.profile B.θ B.α j q.1 q.2 p.1 p.2

def tail (B : Block v P) (q : Plane) :=
  ShapeTail.tail P B.profile B.θ B.α q.1 q.2 3

def route (σ : Bool) (p : Plane) (t : ℝ) : ShapeCut.Box :=
  if σ then (0,t,p) else (t,0,p)

def dir (σ : Bool) : ShapeCut.Box := route σ (0,0) 1

lemma route_deriv (σ : Bool) (p : Plane) :
    HasDerivAt (route σ p) (dir σ) 0 := by
  cases σ
  · exact (hasDerivAt_id' 0).prodMk ((hasDerivAt_const 0 0).prodMk (hasDerivAt_const 0 p))
  exact (hasDerivAt_const 0 0).prodMk ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 p))

lemma route_zero (σ : Bool) (p : Plane) : route σ p 0 = (0,0,p) := by cases σ <;> rfl

lemma rest_eq (B : Block v P) (σ : Bool) (q p : Plane) (t : ℝ) :
    rest B (path σ q t) p = tail B q (route σ p t) := by
  cases σ <;> simp [rest,total,path,tail,route,ShapeTail.tail,ShapeTail.finite,
    ShapeTail.term,ShapeTail.logBox]

lemma tail_bound (B : Block v P) (hr : q.1 ∈ B.K) (hh : q.2 ∈ Ioc (0:ℝ) 1)
    (hp : InBand q.2 p) :
    DifferentiableAt ℝ (tail B q) (0,0,p) ∧ |rest B q p| ≤ q.2^2 ∧
    ‖fderiv ℝ (tail B q) (0,0,p)‖ ≤ q.2^2 := by
  have hz : |p.1| ≤ 8 * Rlog q.2 :=
    le_trans hp (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  obtain ⟨hs,hb⟩ := ShapeTail.estimate B.choice B.profiles B.family B.inside hr hh hz p.2 3
  have ht : q.2 ^ ShapeCut.half 3 = q.2^2 := by
    rw [show ShapeCut.half 3 = ((2:ℕ):ℝ) by norm_num [ShapeCut.half],Real.rpow_natCast]
  have h₁ := hb 0 (by decide)
  have h₂ := hb 1 (by decide)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,ht] at h₁
  rw [norm_iteratedFDeriv_one,ht] at h₂
  have he := rest_eq B true q p 0
  rw [route_zero,basepoint] at he
  rw [he]
  exact ⟨hs.differentiableAt (by simp),h₁,h₂⟩

end Corner.ShapePotential
