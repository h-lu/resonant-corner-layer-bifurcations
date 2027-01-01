module
public import Resonant.Rayleigh.Lipschitz
public import Resonant.FlatForm.Stable

@[expose] public noncomputable section
namespace Corner.Rungs
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}


structure Ground (v : Normal) (S : Scale) (γ : ℝ) : Prop where
  potential : S.L.potential = v.lower
  bottom : S.L.lam 0 = -v.a
  first : S.L.φ 0 = v.φ ∨ S.L.φ 0 = -v.φ
  pos : 0 < γ
  gap : ∀ j : ℕ, j ≠ 0 → γ ≤ S.L.lam j

lemma found (hv : Calibrated v) (hs : S.L.potential = v.lower) :
    ∃ j, S.L.lam j = -v.a := by
  by_contra! hn
  have he := S.L.total_real hv.mode.mem fun j => (S.L.mode j).transfer.orthogonal
    (hs.symm ▸ hv.mode.transfer) S.L.valid.confines (hn j)
  have h := hv.mode.2.2.1
  rw [integral_congr_ae (show (fun t => v.φ t ^ 2) =ᵐ[volume] 0 from
    he.mono fun t ht => by simp [ht])] at h
  simp at h

lemma ground (hv : Calibrated v) (hs : S.L.potential = v.lower) :
    ∃ γ, Ground v S γ := by
  have hm (j : ℕ) : LineMode v.lower (S.L.lam j) (S.L.φ j) := hs ▸ S.L.mode j
  obtain ⟨j,hj⟩ := found hv hs
  have he : S.L.lam 0 = -v.a := le_antisymm ((S.L.ordered (Nat.zero_le _)).trans_eq hj)
    (hv.2.2.2.2.2.1.2 _ _ (hm 0))
  obtain ⟨hsimp,γ,hγ,_,hgap⟩ := hv.laws.2.2.2.2.2.2
  have h₀ := hsimp _ (he ▸ hm 0)
  refine ⟨γ,hs,he,h₀,hγ,fun i hi => hgap _ _ (hm i) ?_⟩
  intro ha
  have ho := S.L.orth i 0 hi
  rcases hsimp _ (ha ▸ hm i) with h|h <;> rcases h₀ with h'|h' <;>
    simp [h,h',← sq,integral_neg,hv.mode.2.2.1] at ho


end Corner.Rungs
