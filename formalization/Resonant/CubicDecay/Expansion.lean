module
public import Resonant.CubicDecay.Triple

@[expose] public noncomputable section
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}


open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

lemma expand (hd : Strip.Valid M h) (hf : rapidWave f) (hg : rapidWave g) :
    tri M h (f+g) (f+g) (f+g) = tri M h f f f + 3*tri M h g f f +
      (tri M h g g g + 3*tri M h f g g) := by
  have hu := add_rapid hf hg
  rw [linear hd hu hu hf hg,cycle M h (f+g) (f+g) f,cycle M h (f+g) (f+g) g,
    linear hd hu hf hf hg,linear hd hu hg hf hg]
  rw [cycle M h (f+g) f f,cycle M h (f+g) f g,cycle M h (f+g) g f,cycle M h (f+g) g g,
    linear hd hf hf hf hg,linear hd hf hg hf hg,linear hd hg hf hf hg,linear hd hg hg hf hg,
    cycle M h f f g,cycle M h f g f,cycle M h g g f,cycle M h g f g]
  ring

lemma real_bound (hd : Strip.Valid M h) (hf : rapidWave f) (hα : ‖α‖ ≤ 1)
    (h₁ : ‖tri M h f f f‖ ≤ b) (h₂ : ‖tri M h (star f) f f‖ ≤ b) :
    ‖bracket (Quartic.forcing M h f α) (Quartic.realWave f α)‖ ≤ 8*b := by
  let a := α • f
  have ha := smul_rapid hf α
  have hw : rapidWave (Quartic.realWave f α) := add_rapid ha (star_rapid ha)
  have hw' : star (Quartic.realWave f α) = Quartic.realWave f α := by
    funext z x
    simp [Quartic.realWave,add_comm]
  have he : bracket (Quartic.realWave f α) (Quartic.forcing M h f α) =
      tri M h (a + star a) (a + star a) (a + star a) := by
    rw [show a + star a = Quartic.realWave f α from rfl,tri,hw']
    congr 1
    funext z x
    simp only [Quartic.forcing,sourceW,Carrier.mult,sq,Pi.mul_apply]
  have hu := star_rapid hf
  have h₃ : ‖tri M h a a a‖ ≤ b := by
    rw [scale_three hd hf hf hf,norm_mul,norm_mul,norm_mul]
    exact le_trans (by calc
      _ ≤ 1*(1*(1*‖tri M h f f f‖)) := by gcongr
      _ = _ := by simp) h₁
  have h₄ : ‖tri M h (star a) a a‖ ≤ b := by
    unfold a
    rw [star_smul,scale_three hd hu hf hf,norm_mul,norm_mul,norm_mul,norm_star]
    exact le_trans (by calc
      _ ≤ 1*(1*(1*‖tri M h (star f) f f‖)) := by gcongr
      _ = _ := by simp) h₂
  rw [← Quartic.bracket_conj hw (Quartic.force_rapid hd hf α),Complex.norm_conj,he,
    expand hd ha (star_rapid ha),mirror,show tri M h a (star a) (star a) =
      conj (tri M h (star a) a a) by rw [← mirror,star_star]]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) (norm_add_le ..)).trans ?_)
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  rw [show ‖(3:ℂ)‖ = 3 by norm_num]
  linarith

end Corner.CubicDecay
