module
public import Resonant.ShapePeel.Head
public import Resonant.Shear.Global

@[expose] public noncomputable section
namespace Corner.ShapePeel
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
open ShapeSlide
open ShapePotential (read)
variable {R T : ShapeOrder.Family} {A E : ℕ → Profile}
open ShapeKinetic

variable {Z : ShapePencil.Entries}

def discrepancy (B : Block v P) (S : Scale) (i j : Axis) (A : ℕ → Profile) (n : ℕ) :
    ShapeOrder.Family := fun q p =>
  Shear.normalized S (B.Y q.1) i j q.2 p - switch (B.Y q.1) q.2 p.1 * (q.2 * sample A n q p)

lemma Expansion.local_bound (H : Expansion B Z) (hk : K ⊆ interior B.K) (hc : IsCompact K)
    (hs : S.L.potential = v.lower) (i j : Axis) (n : ℕ) :
    Size K (n+1) (discrepancy B S i j (Z i j) n) := by
  have ht := (gate_size K).mul (H.rem hk hc i j n)
  rw [zero_add] at ht
  apply ht.congr
  filter_upwards [inside K,pos K,ShapeKinetic.valid hk] with y hy hh hv
  have he := Shear.restore hs (B.Y y.1.1) ⟨y.1.2,y.2,hy.2⟩ i j hh
  rw [ShapeKinetic.change_eq B hy.2 hv.self_of_nhds] at he
  simp only [Pi.mul_apply,Pi.sub_apply,step,discrepancy,he,mul_sub]
  rfl

theorem Expansion.global_bound (H : Expansion B Z) (hk : K ⊆ interior B.K) (hc : IsCompact K)
    (hs : S.L.potential = v.lower) (i j : Axis) (n : ℕ) :
    ∃ m : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ p,
      |discrepancy B S i j (Z i j) n (ρ,h) p| ≤ C * h^(n+1) * (1+|p.1|)^m := by
  obtain ⟨m,C,hC,he⟩ := H.local_bound hk hc hs i j n
  refine ⟨m,C,hC,?_⟩
  filter_upwards [freq.mp he,B.regular] with h ht hh ρ hr p
  by_cases hp : InBand h p
  · exact ht _ hr p hp
  have hd := (hh _ (interior_subset (hk hr))).toValid
  rw [discrepancy,Shear.outside hd S hp,hd.off (le_of_not_ge hp),zero_mul,sub_zero,abs_zero]
  have := hd.hp
  positivity

end Corner.ShapePeel
