module
public import Resonant.SlowEnergy.Stage

@[expose] public noncomputable section
namespace Corner.SlowEnergy
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}

lemma increment (H : Ready v S M h n) (hg : Ground v S γ)
    (E : Stage v S M h n) : Stage v S M h (n+1) := by
  intro m u hu
  let D := factor v S M h^n * waveNorm u
  have hf : 0 ≤ factor v S M h := zero_le_one.trans H.ge
  have hd : 0 ≤ D := mul_nonneg (pow_nonneg hf _) (wave_nonneg _)
  have hs := size_nn S M h (angle n u)
  have hr := rapid (SlowSpan.rapid hu) n
  have he := H.test E hu D rfl
  have ht : size S M h (angle n u) ≤ charge v S * D := by
    apply absorb hs hd (wave_nonneg _) (E _ _ hu).1 H.small
    rw [size_formula H.cal H.low hr]
    exact add_le_add_left he _
  rw [pow_succ',mul_assoc]
  constructor
  · have hh := advance H.smooth.1 H.root_pos (root_power H.valid.hp.le)
      hs hd (charge_nn ..) ht ((kinetic H.cal hg hr M h).trans he)
    rw [next]
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ hd)
    rw [factor,mul_comm (cap _ _ _)]
    exact mul_le_mul_of_nonneg_left ((le_max_right ..).trans (le_max_right ..))
      (zero_le_one.trans (speed_ge H.root_pos H.root_le))
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with h|h
  · rw [h]
    exact ht.trans (mul_le_mul_of_nonneg_right
      (((le_max_left ..).trans (le_max_right ..)).trans
        (factor_ge v S M H.root_pos H.root_le)) hd)
  exact ((E _ _ hu).2 i h).trans (le_mul_of_one_le_left hd H.ge)

def Regular (S : Scale) (M : Cylinder) :=
  ∀ n, ∀ᶠ h in 𝓝[>] (0:ℝ), Thin S M h n

theorem stages (hv : Calibrated v) (hg : Ground v S γ)
    (hm : ModelSmooth M) (hr : Regular S M) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Stage v S M h n := by
  induction n with
  | zero => exact Eventually.of_forall (start v S M)
  | succ n ih =>
    filter_upwards [ih,Strip.valid hm,hr n,controlled M n,small] with h ht hd hh hc hp
    exact increment ⟨hv,hm,hd,hg.potential,hh,hc,hp.1,hp.2.1,hp.2.2.2⟩ hg ht

theorem bounds (hv : Calibrated v) (hg : Ground v S γ)
    (hm : ModelSmooth M) (hr : Regular S M) (n : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ m u, u ∈ SlowSpan.sector v M h m →
      size S M h (angle n u) ≤ C * speed h ^ n * waveNorm u := by
  have hc : 0 < cap v S M := zero_lt_one.trans_le (cap_ge ..)
  have hp : 0 < charge v S := by unfold charge; positivity
  refine ⟨charge v S * cap v S M ^ n,by positivity,?_⟩
  filter_upwards [stages hv hg hm hr n,Strip.valid hm,hr n,controlled M n,small]
    with h he hd ht hc' hs m u hu
  have H : Ready v S M h n :=
    ⟨hv,hm,hd,hg.potential,ht,hc',hs.1,hs.2.1,hs.2.2.2⟩
  have ht' := H.test he hu _ rfl
  have hf : 0 ≤ factor v S M h := zero_le_one.trans H.ge
  have hh := rapid (SlowSpan.rapid hu) n
  rw [mul_assoc (charge v S) (cap v S M^n),← mul_pow,mul_assoc]
  refine absorb (size_nn ..) (mul_nonneg (pow_nonneg hf _) (wave_nonneg _))
    (wave_nonneg _) (he m u hu).1 H.small ?_
  rw [size_formula hv hg.potential hh]
  exact add_le_add_left ht' _

end Corner.SlowEnergy
