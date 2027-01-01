module
public import Resonant.FlatForm.Stable

@[expose] public noncomputable section
namespace Corner.Band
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
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}
open Asymptotics FlatForm
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]


structure Point where
  h : ℝ
  p : Plane
  inside : InBand h p

def limit := comap Point.h (𝓝[>] (0:ℝ))
def W (q : Point) := width q.h
def E (q : Point) := q.h * W q
def T (q : Point) := rate q.h
def loc (q : Point) : Plane := (q.h * q.p.1, q.p.2)

lemma freq {P : Point → Prop} :
    (∀ᶠ q in limit, P q) ↔ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p (hp : InBand h p), P ⟨h,p,hp⟩ := by
  rw [limit,eventually_comap]
  apply eventually_congr
  filter_upwards with h
  constructor
  · exact fun he p hp => he ⟨h,p,hp⟩ rfl
  · rintro he ⟨a,p,hp⟩ rfl
    exact he p hp

lemma tend : Tendsto Point.h limit (𝓝[>] (0:ℝ)) := tendsto_comap
lemma pos : ∀ᶠ q in limit, 0 < q.h := tend.eventually self_mem_nhdsWithin

lemma one_W (q : Point) : 1 ≤ W q := one_width _
lemma zW (q : Point) : |q.p.1| ≤ W q := q.inside.trans (le_add_of_nonneg_left zero_le_one)

lemma e0 : Tendsto E limit (𝓝 0) := by
  have h := widths 1
  simp only [pow_one] at h
  exact h.comp tend

lemma t0 : Tendsto T limit (𝓝 0) := small.comp tend

lemma near : Tendsto (fun q => (loc q).1) limit (𝓝 0) := by
  apply squeeze_zero_norm' _ e0
  filter_upwards [pos] with q hq
  rw [Real.norm_eq_abs,loc,abs_mul,abs_of_pos hq]
  exact mul_le_mul_of_nonneg_left (zW q) hq.le

lemma he : Point.h =O[limit] E := by
  apply isBigO_of_le
  intro q
  rw [E,norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) ((one_W q).trans (le_abs_self _))

lemma et : E =O[limit] T := by
  apply isBigO_of_le
  intro q
  rw [show T q = E q * W q by unfold T E W rate; ring,norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) ((one_W q).trans (le_abs_self _))

lemma t1 : T =O[limit] fun _ => (1:ℝ) := isBigO_const_of_tendsto t0 one_ne_zero


end Corner.Band
