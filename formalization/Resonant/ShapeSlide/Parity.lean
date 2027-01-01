module
public import Resonant.ShapeSlide.Slide

@[expose] public noncomputable section
namespace Corner.ShapeSlide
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

lemma difference (hu : Radial I U) (hv : Radial I V) : Radial I (U - V) :=
  ⟨fun p hp => (hu.smooth p hp).sub (hv.smooth p hp),fun ρ hr x => by
    simp only [Pi.sub_apply,hu.periodic ρ hr,hv.periodic ρ hr]⟩

def backwards (U : Profile) : Profile := fun p r => U p (-r)

lemma back (hu : Radial I U) : Radial I (backwards U) := by
  refine ⟨fun p hp => ?_,fun ρ hr x => funext fun r => congrFun (hu.periodic ρ hr x) (-r)⟩
  have hs : ContDiffAt ℝ ∞ (Function.uncurry U) (p,-(0:ℝ)) := by
    rw [neg_zero]; exact hu.smooth p hp
  exact hs.comp (f := fun q : Plane × ℝ => (q.1,-q.2)) (p,0)
    (contDiffAt_fst.prodMk contDiffAt_snd.neg)

lemma odd_part (D : Domain I K) (hu : Radial I U) :
    Rated K false 1 (slide U - reverse (slide U)) := by
  apply (first D (difference hu (back hu))
    (by intro ρ _ x; simp [backwards])).eq
  intro q p
  simp only [slide,Pi.sub_apply,backwards,reverse,ShapeOrder.flip,mul_neg]

lemma cancellation (D : Domain I K) (hu : Radial I U) (hz : Vanishes I U) :
    ShapeOrder.Pure K 1 (slide U) := by
  have hs : Radial I (U + backwards U) := by
    refine ⟨fun p hp => (hu.smooth p hp).add ((back hu).smooth p hp),fun ρ hr x => ?_⟩
    simp only [Pi.add_apply,hu.periodic ρ hr,(back hu).periodic ρ hr]
  have he (p : Plane) : Function.Even ((U+backwards U) p) := fun r => by
    simp [backwards,add_comm]
  refine ⟨first D hu hz,(second D hs (by
    intro ρ hr x; simp [backwards,hz ρ hr]) he).eq ?_⟩
  intro q p
  simp only [slide,Pi.add_apply,Pi.mul_apply,backwards,reverse,ShapeOrder.flip,mul_neg,ShapeOrder.const,one_mul]

lemma mul (D : Domain I K) (hu : Radial I U) (e : ℝ) {F : ShapeOrder.Family}
    (hf : ShapeOrder.Pure K e F) : ShapeOrder.Pure K e (F * slide U) :=
  hf.mul (rated D hu false) (odd_part D hu)

end Corner.ShapeSlide
