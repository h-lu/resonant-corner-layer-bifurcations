module
public import Resonant.CubicDecay.Decay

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

def tri (M : Cylinder) (h : ℝ) (f g w : Wave) := bracket (star f) (Carrier.mult M h (g*w))

lemma cycle (M : Cylinder) (h : ℝ) (f g w : Wave) : tri M h f g w = tri M h g w f := by
  unfold tri bracket
  congr 1
  funext z x
  simp only [Carrier.mult,Pi.star_apply,star_star,Pi.mul_apply]
  ring

lemma exchange (M : Cylinder) (h : ℝ) (f g w : Wave) : tri M h f g w = tri M h f w g := by
  rw [tri,mul_comm,tri]

lemma mirror (M : Cylinder) (h : ℝ) (f g w : Wave) :
    tri M h (star f) (star g) (star w) = conj (tri M h f g w) := by
  have hm : Carrier.mult M h (star g * star w) = star (Carrier.mult M h (g*w)) := by
    funext z x
    simp [Carrier.mult,star_mul,mul_comm]
  rw [tri,hm,Packets.bracket_star,tri]

lemma linear (hd : Strip.Valid M h) (hf : rapidWave f) (hg : rapidWave g)
    (hw : rapidWave w) (hu : rapidWave u) :
    tri M h f g (w+u) = tri M h f g w + tri M h f g u := by
  have hm : Carrier.mult M h (g*(w+u)) = Carrier.mult M h (g*w) + Carrier.mult M h (g*u) := by
    funext z x
    simp [Carrier.mult,mul_add]
  rw [tri,hm]
  exact Quartic.bracket_add (star_rapid hf) (hd.mult_rapid (mul_rapid hg hw))
    (hd.mult_rapid (mul_rapid hg hu))

lemma scaled (hd : Strip.Valid M h) (hf : rapidWave f) (hg : rapidWave g)
    (hw : rapidWave w) (α : ℂ) :
    tri M h f g (α • w) = α * tri M h f g w := by
  have hm : Carrier.mult M h (g*(α • w)) = α • Carrier.mult M h (g*w) := by
    funext z x
    simp only [Carrier.mult,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [tri,hm]
  exact Quartic.bracket_mul (star_rapid hf) (hd.mult_rapid (mul_rapid hg hw)) α

lemma scale_three (hd : Strip.Valid M h) (hf : rapidWave f) (hg : rapidWave g)
    (hw : rapidWave w) (α β γ : ℂ) :
    tri M h (α • f) (β • g) (γ • w) = γ * (α * (β * tri M h f g w)) := by
  rw [scaled hd (smul_rapid hf _) (smul_rapid hg _) hw,cycle,
    scaled hd (smul_rapid hg _) hw hf,cycle M h (β • g),
    scaled hd hw hf hg,cycle M h w f g]

end Corner.CubicDecay
