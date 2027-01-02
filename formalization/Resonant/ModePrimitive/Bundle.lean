module
public import Resonant.ModePrimitive.Between

@[expose] public noncomputable section
namespace Corner.ModePrimitive
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open SlowEnergy (Thin price price_nn)
variable {f₁ g₁ f₂ g₂ : Wave}

def fiber (I : Set Meridian.Index) (z : ℤ) := {q ∈ I | q.2 = z}

lemma coeff_sum (F : Finset ℤ) (v : ℤ → graph S.A) (q : Meridian.Index) :
    ModeCut.coeff (∑ i ∈ F, v i) q = ∑ i ∈ F, ModeCut.coeff (v i) q := by
  simp only [ModeCut.coeff,map_sum,inner_sum]

lemma expand (F : Finset ℤ) (hf : ∀ q ∈ I, q.2 ∈ F) (hu : u ∈ band S I) :
    ∑ z ∈ F, keep (fiber I z) u = u := by
  apply ModeCut.ext
  intro q
  rw [coeff_sum]
  by_cases hq : q ∈ I
  · rw [Finset.sum_eq_single_of_mem q.2 (hf q hq)]
    · exact on_band u ⟨hq,rfl⟩
    intro z _ hz
    exact off (ModeCut.mem _ _) (fun h => hz h.2.symm)
  simp [filter_coeff,off hu hq]

def Apart (I K : Set Meridian.Index) (D : ℝ) :=
  ∀ p ∈ I, Far K p.2 D

theorem bundle (hm : ModelSmooth M) (hd : Strip.Valid M h) (ht : Thin S M h n)
    (hl : u ∈ band S I) (hr : w ∈ band S K) (ha : Apart I K D) (hp : 0 < D)
    (F : Finset ℤ) (hf : ∀ q ∈ I, q.2 ∈ F) :
    ‖⟪u,Strip.patch S M h w⟫_ℂ‖ ≤
      F.card * ((D⁻¹)^n * loss M h * normE M h w * normE M h u) := by
  have hh := loss_nn M hd.hp
  have hn := nn M h w
  have hk := nn M h u
  have ht' : ⟪u,Strip.patch S M h w⟫_ℂ =
      ∑ z ∈ F, ⟪keep (fiber I z) u,Strip.patch S M h w⟫_ℂ := by
    conv_lhs => rw [← expand F hf hl,sum_inner]
  rw [ht',← nsmul_eq_mul,← Finset.sum_const]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun z _ => ?_)
  by_cases hz : ∃ p ∈ I, p.2 = z
  · obtain ⟨p,hi,rfl⟩ := hz
    exact (between hm hd ht (ModeCut.mem (fiber I p.2) u) (fun _ hq => hq.2)
      hr (ha p hi) hp).trans (mul_le_mul_of_nonneg_left (contract ..) (by positivity))
  have he : keep (fiber I z) u = 0 := by
    apply ModeCut.ext
    intro q
    rw [off (ModeCut.mem _ _) (show q ∉ fiber I z from fun h => hz ⟨q,h⟩),
      ModeCut.coeff,map_zero,inner_zero_right]
  rw [he,inner_zero_left,norm_zero]
  positivity

end Corner.ModePrimitive
