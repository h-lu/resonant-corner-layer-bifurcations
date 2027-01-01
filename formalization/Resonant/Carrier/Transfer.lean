module
public import Resonant.Carrier.Window

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


lemma Approx.residual (ha : Approx v M h B f w)
    (hd : Strip.Valid M h) (hs : S.L.potential = v.lower)
    (hc : FlatForm.Control S M h (C*rate h)) (hg : rapidWave g)
    (he : waveNorm (g-f) ≤ A*rate h) :
    Residual v M h ((9*C*B+B+A)*rate h) g w := by
  have hh := hd.hp.le
  have hp := rate_pos hd.hp
  have hu := hc.1
  have hv := (wave_nonneg _).trans he
  have ht := ha.pos
  refine ⟨ha.sol,?_,fun u hr => ?_⟩
  · rw [add_mul,add_mul]
    exact add_nonneg (add_nonneg (by nlinarith only [mul_nonneg hu ht]) (by positivity)) hv
  have h₁ := (hc.bound hd hs hr ha.sol).trans (mul_le_mul_of_nonneg_left ha.bounded
    (mul_nonneg (mul_nonneg (by norm_num) hu) (Trial.nonneg hh u)))
  have h₂ := (ha.weak hh hs hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_rate hh) ht) (Trial.nonneg hh u))
  have h₃ := (norm_bound (sub_rapid hg ha.rhs) hr).trans
    (mul_le_mul he (le_size hh u) (wave_nonneg _) hv)
  rw [Trial.norm_conj (sub_rapid hg ha.rhs) hr,bracket_sub hr hg ha.rhs,norm_sub_rev] at h₃
  exact ((norm_sub_le_norm_sub_add_norm_sub _ (FlatForm.core S M h hr ha.sol) _).trans
    (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ (bracket u f) _).trans
      (add_le_add h₂ h₃)))).trans_eq (by ring)

lemma Approx.pair (ha : Approx v M h B f w) (hh : 0 ≤ h) (hg : rapidWave g)
    (he : waveNorm (g-f) ≤ A*rate h) (hc : ‖(b:ℂ) + bracket f w‖ ≤ C*h) (hp : 0 ≤ C) :
    ‖(b:ℂ) + bracket g w‖ ≤ (C+A*B)*rate h := by
  have ht := (norm_bound (sub_rapid hg ha.rhs) ha.sol).trans
    (mul_le_mul he (ha.bound hh) (wave_nonneg _) ((wave_nonneg _).trans he))
  have hy : bracket (g-f) w = bracket g w - bracket f w := by
    rw [← bracket_conj ha.sol (sub_rapid hg ha.rhs),bracket_sub ha.sol hg ha.rhs,map_sub,
      bracket_conj ha.sol hg,bracket_conj ha.sol ha.rhs]
  rw [hy] at ht
  rw [show (b:ℂ)+bracket g w = (b:ℂ)+bracket f w + (bracket g w-bracket f w) by ring]
  exact (norm_add_le ..).trans ((add_le_add
    (hc.trans (mul_le_mul_of_nonneg_left (le_rate hh) hp)) ht).trans_eq (by ring))

lemma Approx.source_bound (ha : Approx v M h B f w) (hg : rapidWave g) (hp : 0 ≤ A)
    (he : waveNorm (g-f) ≤ A*rate h) (hc : rate h ≤ 1) : waveNorm g ≤ B+A := by
  have ht := wave_add ha.rhs (sub_rapid hg ha.rhs)
  rw [add_sub_cancel] at ht
  exact ht.trans (add_le_add ha.source (he.trans (mul_le_of_le_one_right hp hc)))


end Corner.Carrier
