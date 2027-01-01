module
public import Resonant.Strip.Polar

@[expose] public noncomputable section
namespace Corner.Strip
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale}
variable {F G : Field}
variable {u₀ u₁ : Triple} {i₀ j₀ : Axis} {r : Row} {P Q : Matrix}


def raw (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (u w : WaveJet) (z x : ℝ) : ℂ :=
    let r := h * M.a x * z
    let s := switch M h z
    let product := sesq (u.z z x) (w.z z x) +
      ((h*M.ρ)^2 : ℝ) * sesq (u.x z x) (w.x z x) +
      (2*v.lower z : ℝ)*sesq (u.val z x) (w.val z x)
    let localForm :=
      ((M.b r x / M.a x)^2 : ℝ) * sesq (jetNormal M h u z x) (jetNormal M h w z x) +
      ((h*M.ρ*M.b r x / (M.a x*M.c r x))^2 : ℝ) *
        sesq (jetTangent M h u z x) (jetTangent M h w z x) +
      ((M.b r x)^2 * M.potential h z x : ℝ) * sesq (u.val z x) (w.val z x)
    product + (s : ℂ)*(localForm-product) + ((h*m)^2 : ℝ)*sesq (u.val z x) (w.val z x)

lemma jetForm_raw (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (u w : WaveJet) :
    jetForm v M h m u w = cylInt (raw v M h m u w) := rfl

def triple (u : WaveJet) (p : Plane) : Triple :=
  ![u.val p.1 p.2,u.z p.1 p.2,u.x p.1 p.2]

def blended (S : Scale) (M : Cylinder) (h : ℝ) (p : Plane) (u w : Triple) :=
  polar (flat S M h p) u w + polar (delta S M h p) u w

lemma blend_eq (S : Scale) (M : Cylinder) (h : ℝ) (p : Plane) (u w : Triple) :
    blended S M h p u w =
      (1-(switch M h p.1:ℂ))*polar (flat S M h p) u w +
      (switch M h p.1:ℂ)*polar (curved M h p) u w := by
  rw [blended,polar_delta]
  ring

namespace Valid
variable (H : Valid M h)
include H

lemma normal_eq (hp : InBand h p) (u : WaveJet) :
    pair (dZ M h p) (triple u p) = jetNormal M h u p.1 p.2 := by
  rw [pair_z,jetNormal,H.logZ hp]
  rfl

lemma tangent_eq (hp : InBand h p) (u : WaveJet) :
    pair (dX M h p) (triple u p) = jetTangent M h u p.1 p.2 := by
  rw [pair_x,jetTangent,H.logX hp]
  rfl

lemma raw_eq (hs : S.L.potential = v.lower) (m : ℕ) (u w : WaveJet) (p : Plane) :
    raw v M h m u w p.1 p.2 =
      blended S M h p (triple u p) (triple w p) +
      ((h*m)^2:ℝ)*sesq (u.val p.1 p.2) (w.val p.1 p.2) := by
  rw [raw,blended,polar_delta,polar_flat,linear,hs]
  by_cases hp : InBand h p
  · rw [polar_curved,H.normal_eq hp,H.normal_eq hp,H.tangent_eq hp,H.tangent_eq hp]
    rfl
  · rw [H.off (le_of_not_ge hp),Complex.ofReal_zero,zero_mul,zero_mul]
    rfl

end Valid


end Corner.Strip
