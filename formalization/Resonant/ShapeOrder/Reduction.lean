module
public import Resonant.ShapeOrder.Support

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
variable {F G H J : Family}

open ShapeSpeed

def Slots (B : Block v P) (S : Scale) (K : Set ℝ) :=
  ∀ i j, Strong K i j (matrix B S i j)

lemma tests_hold (hk : K ⊆ interior B.K)
    {k : ℕ} (hk' : 0 < k) (h : ∀ (a : Option Bool) (i j : Axis),
      TraceBounds K k i j (trace a (matrix B S i j))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ a, Estimates t k k (system B S a (ρ,t)) := by
  have hm := eventually_all.mpr fun a => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (h a i j).global
  filter_upwards [hm,B.open_at] with t ht ho ρ hr a
  have hu := system_slab (ho ρ (hk hr)) S a
  exact ⟨by exact_mod_cast hk',hu,system_symm B S a (ρ,t),fun i j => (ht a i j ρ hr (hu i j)).1,
    fun i j => (ht a i j ρ hr (hu i j)).2⟩

theorem tested (hk : K ⊆ interior B.K) (hT : Slots B S K) : TestedBlock B K S := by
  have hh := eventually_all.mpr fun a => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (hT i j).traces a
  obtain ⟨k,hk',ht⟩ := ((eventually_gt_atTop 0).and hh).exists
  refine ⟨k,k,by exact_mod_cast hk',?_⟩
  filter_upwards [tests_hold hk hk' ht] with h hh ρ hr
  exact ⟨hh ρ hr none,fun σ => hh ρ hr (some σ)⟩

end Corner.ShapeOrder
