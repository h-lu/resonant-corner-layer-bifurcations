module
public import Resonant.ShapeKinetic.Mixed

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

def read (U : Profile) : ShapeOrder.Family := fun q p => U (q.1,p.2) p.1
def factor : ShapeOrder.Family := fun q _ => q.1

lemma read_size (D₀ : ShapeSlide.Domain I K) (hu : Growing I n U) : Size K 0 (read U) := by
  obtain ⟨C,hC,hb⟩ := hu.value D₀.inside D₀.compact
  refine ⟨n,C,hC,?_⟩
  filter_upwards [inside K] with y hy
  rw [pow_zero,mul_one]
  exact hb _ hy.1 _ _

lemma factor_size (hc : IsCompact K) : Size K 0 factor := by
  obtain ⟨A,hA⟩ := hc.isBounded.exists_norm_le
  refine ⟨0,|A|+1,by positivity,?_⟩
  filter_upwards [inside K] with y hy
  rw [factor,GroundForm.height,pow_zero,pow_zero,mul_one,mul_one]
  exact (hA _ hy.1).trans ((le_abs_self _).trans (by linarith))

lemma read_deriv (hu : Growing I n U) (hr : ρ ∈ I) (z x : ℝ) :
    HasDerivAt (fun t => U (ρ*Real.exp t,x) z)
      (ρ * ShapeODE.shape U (ρ,x) z) 0 := by
  have hs := ((hu.smooth_at z ρ hr).2 x).differentiableAt (by simp)
  have he := hs.hasFDerivAt.comp_hasDerivAt ρ
    ((hasDerivAt_id' ρ).prodMk (hasDerivAt_const ρ x))
  have hx : HasDerivAt (fun t => ρ*Real.exp t) ρ 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul ρ
  have hd : HasDerivAt (fun r => U (r,x) z) (ShapeODE.shape U (ρ,x) z) (ρ*Real.exp 0) := by
    rw [Real.exp_zero,mul_one]; exact he
  rw [mul_comm]
  exact hd.comp 0 hx

lemma read_rate (D₀ : ShapeSlide.Domain I K) (hu : Growing I n U) :
    Rated K false 0 (read U) := by
  apply Rated.build (ShapeOrder.Along.bare (read_size D₀ hu))
  rintro (_|_)
  · have hh : Size K 0 (read (ShapeODE.shape U)) :=
      read_size D₀ (hu.direction D₀.opened (1,0))
    refine ⟨_,ShapeOrder.Along.bare ((factor_size D₀.compact).mul hh),?_⟩
    filter_upwards [inside K] with y hy
    exact read_deriv hu (D₀.inside hy.1) y.2.1 y.2.2
  exact ⟨_,ShapeOrder.Along.zero K false 0,Eventually.of_forall fun y =>
    hasDerivAt_const _ (read U y.1 y.2)⟩

def term (B : Block v P) (n : ℕ) := read (ShapeCut.rad P (B.profile n))

lemma rated_term (B : Block v P) (D₀ : ShapeSlide.Domain P.I K) (n : ℕ) :
    Rated K false 0 (term B n) :=
  read_rate (n := n+1) D₀ (ShapeCut.growth B.family (by
    simpa only [Nat.cast_add,Nat.cast_one,add_comm] using B.profiles.data n))

end Corner.ShapePotential
