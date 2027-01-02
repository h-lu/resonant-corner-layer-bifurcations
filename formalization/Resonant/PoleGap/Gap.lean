module
public import Resonant.PoleGap.Scale

@[expose] public noncomputable section
namespace Corner.PoleGap
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}

def Wide (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) :=
  ∀ l u, CMode v M h m l u → h^4 < |l|

def Protected (v : Normal) (M : Cylinder) (L : Levels) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m → v.a/8 ≤ (h*m)^2 →
    ∀ τ, Wide v M h (degree τ m)

lemma protect (R : Roots v (Icc a b) U H j C)
    (D : ModeGap.Setting v S M (U M.ρ) ψ) (ha : 0 < a)
    (hk : M.ρ ∈ Icc a b) (hx : Sparse H (Icc a b) M.ρ) :
    Protected v M (U M.ρ) := by
  have hv := D.cal.a_pos
  obtain ⟨A,hA,B,_,h₀⟩ := controls R D hk
  obtain ⟨q,hq,hq₁,hq₂⟩ := choose hv a C A B M.ρ
  obtain ⟨k,hk'⟩ := eventually_atTop.mp ((hx q).and (eventual_weight q))
  filter_upwards [eventually_mem_nhdsWithin,h₀,many hv k,
    Quartic.pair_center D.cal D.smooth D.torus D.waves 4,
    Azimuth.exact_levels D.cal D.smooth D.waves.1] with h hh he hm hd hz n m hc ht τ y u hu
  change 0 < h at hh
  obtain ⟨i,σ,rfl⟩ := hz.covers _ y u hu
  by_contra! hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he n m false ((hd n m hc.1 hc.2.2).2 _)
  obtain ⟨g₁,g₂,g₃,g₄⟩ := he _ _ _ hn
  obtain ⟨hs,hw⟩ := hk' m (hm m ht)
  have hb := upper hh h₂
  have hf := fast R ha hv h₁ g₁ hw (size hv ha R.pos hh D.smooth.1 hb hq₂
    (distance ht h₃ g₃)) σ
  have hx' := hs τ σ n i
    (index hh ht ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hh.le).trans h₂) hq)
    (index hh ht ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hh.le).trans g₂) hq) hf
  apply hx'.not_ge
  refine (abs_sub_le _ ((h^2)⁻¹) _).trans ?_
  rw [abs_sub_comm _ (inverse (H i (degree τ m) σ) M.ρ)]
  exact (add_le_add h₄ g₄).trans (window hh hA hb hq₁)

end Corner.PoleGap
