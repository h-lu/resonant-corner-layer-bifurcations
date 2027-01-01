module
public import Resonant.BlockDegree.Exact
public import Resonant.CenterBlocks.Inverse
public import Resonant.Quartic.Low

@[expose] public noncomputable section
namespace Corner.SmallRoot
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open CenterRank (single)
open BandRank (Slice box)
open BlockDegree (Ready Narrow Enough)
open Away (Regime)
open Centers (admissible)
variable {k n m j p : ℕ} {x y : E k} {a b c h t ε K J T S δ ρ C : ℝ}
  {v : Normal} {M : Cylinder} {A : Set ℝ} {L : Levels} {ψ : Traveling} {σ : Bool}
  {e : Fin k → Packet 1} {u w z : Packet 1} {l : ℤ} {f g : Wave} {α β : ℂ}
  {ι : Type} {R : Regime ι} {Z : ℕ → ℝ}

open HarmonicBlock

lemma pair_eq (P : Packets.System v (single M) h) (H : Slice v M h m) (hm : 0 < m)
    (ha : ∀ a ∈ A, |a| ≤ h^8) (hu : u ∈ PacketSpace.band v (single M) h A) :
    u = pair 0 m (u 0 m) := by
  have hr := BandRank.real hu
  ext1 i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  ext1 d
  by_cases hd : d.natAbs = m
  · have hh : d = (m:ℤ) ∨ d = -(m:ℤ) := by omega
    rcases hh with rfl|rfl
    · exact (pos hm _ _).symm
    rw [Packets.mirror hr,reflected,pos hm]
  rw [BandRank.active (l := 0) P H ha hu hd,away hd]

lemma fourth (P : Packets.System v (single M) h) (H : Slice v M h m) (hm : 0 < m)
    (ha : ∀ a ∈ A, |a| ≤ h^8) (he : MFrame v (single M) h A e)
    (hg : Quartic.Allowed v M h m) (hf : rapidWave f) (hx : packetSum e x = pair 0 m f)
    (hj : ModelCoefficients v (single M) h e x Z) : RealQuartic v M h m f (2*Z 4) := by
  have ht := H.allowed.resolve_right hm.ne'
  obtain ⟨Y,hY,hb⟩ := hj.2.2.2.2
  have hi (j : ℕ) (hne : j ≠ m) (hgap : Quartic.Gap v M h j) :=
    CenterBlocks.component_inverse (i := (0:Fin 1)) (m := j) P he hY (Or.inl ht)
      (fun i => BandRank.active P H ha (CenterBlocks.column P he i)
        (show (j:ℤ).natAbs ≠ m by simpa)) hgap
  have h₁ := hi 0 (by omega) hg.zero
  have h₂ := hi (2*m) (by omega) hg.twice
  rw [hx,Nat.cast_zero,CenterBlocks.factor_zero hm] at h₁
  rw [hx,CenterBlocks.factor_twice hm] at h₂
  obtain ⟨hk,hw⟩ := Quartic.sources hg.valid hf
  obtain ⟨a,ha,_⟩ := Quartic.pairing hg.calibration hg.valid hg.zero.regular hk
  have h₃ := CenterBlocks.double ((P.bound 0).data P.matchProfile 0) hk h₁ ha
  have h₄ := Quartic.real_value ((P.bound 0).data P.matchProfile (2*m)) hw h₂
  refine ⟨a,_,ha,⟨_,h₂,h₄⟩,?_⟩
  rw [hx,CenterBlocks.pair_three P.S hg.valid ht hf hY.1,h₃,
    ← Quartic.bracket_conj hw h₂.1,Complex.conj_re] at hb
  linarith

end Corner.SmallRoot
