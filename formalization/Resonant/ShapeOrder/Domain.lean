module
public import Resonant.ShapeSpeed.Apply

@[expose] public noncomputable section
namespace Corner.ShapeOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundForm
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {m₁ m₂ : ℕ} {κ : Bool} {e : ℝ}

abbrev Sample := Plane × Plane
abbrev Family := Plane → Strip.Field

def tests (K : Set ℝ) : Filter Sample :=
  comap (fun y => y.1.2) (𝓝[>] (0:ℝ)) ⊓
    𝓟 {y : Sample | y.1.1 ∈ K ∧ InBand y.1.2 y.2}

lemma freq {R : Sample → Prop} :
    (∀ᶠ y in tests K, R y) ↔
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ p, InBand h p → R ((ρ,h),p) := by
  rw [tests,eventually_inf_principal,eventually_comap]
  apply eventually_congr
  filter_upwards with h
  constructor
  · exact fun he ρ hr p hp => he ((ρ,h),p) rfl ⟨hr,hp⟩
  · rintro he ⟨⟨ρ,a⟩,p⟩ rfl hq
    exact he ρ hq.1 p hq.2

lemma time (K : Set ℝ) : Tendsto (fun y => y.1.2) (tests K) (𝓝[>] (0:ℝ)) :=
  tendsto_comap.mono_left inf_le_left

lemma pos (K : Set ℝ) : ∀ᶠ y in tests K, 0 < y.1.2 :=
  (time K).eventually self_mem_nhdsWithin

lemma inside (K : Set ℝ) : ∀ᶠ y in tests K, y.1.1 ∈ K ∧ InBand y.1.2 y.2 :=
  freq.mpr (Eventually.of_forall fun _ _ hr _ hp => ⟨hr,hp⟩)

lemma shrink (K : Set ℝ) : Tendsto (fun y => y.1.2*y.2.1) (tests K) (𝓝 0) := by
  apply squeeze_zero_norm' _ (Strip.shrink.comp (time K))
  filter_upwards [inside K,pos K] with y hy hh
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left hy.2 hh.le

def flip (p : Plane) : Plane := (-p.1,p.2)

lemma mirror (K : Set ℝ) : Tendsto (fun y => (y.1,flip y.2)) (tests K) (tests K) := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro s hs
  apply freq.mpr
  filter_upwards [freq.mp (show ∀ᶠ y in tests K, y ∈ s from hs)] with h hh ρ hr p hp
  exact hh ρ hr (flip p) (by simpa only [flip,InBand,abs_neg] using hp)

def reverse (F : Family) : Family := fun q p => F q (flip p)

def dot (σ : Bool) (F : Family) : Family :=
  fun q p => deriv (fun t => F (ShapeSpeed.path σ q t) p) 0

def angular (F : Family) : Family := fun q => alongX (F q)

def const (c : ℝ) : Family := fun _ _ => c
def step : Family := fun q _ => q.2
def normal : Family := fun _ p => p.1

end Corner.ShapeOrder
