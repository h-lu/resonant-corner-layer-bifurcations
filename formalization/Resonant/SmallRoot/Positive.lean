module
public import Resonant.SmallRoot.Low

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

lemma positive (P : Packets.System v (single M) h) (H : Slice v M h m) (hm : 0 < m)
    (ha : ∀ a ∈ A, |a| ≤ h^9) (hz : (0:ℝ) ∈ A) (hε : 0 ≤ ε)
    (hg : Quartic.Allowed v M h m)
    (hp : ∀ f ∈ MeridianSpan v M h m (h^9), 2*(bracket f f).re = 1 →
      ∃ a, RealQuartic v M h m f a ∧ h^(9:ℝ) ≤ a) : Ready v M h A ε := by
  have hh := H.small
  have h₈ : ∀ a ∈ A, |a| ≤ h^8 := fun a he =>
    (ha a he).trans (pow_le_pow_of_le_one hh.1.le hh.2 (by decide))
  obtain ⟨k,_,hc⟩ := BandRank.count P (q := fun _ => m) (fun _ => H) h₈
  obtain ⟨e,he,_⟩ := PacketFrame.basis P hc
  have hr (x : E k) := Packets.combination he.2.1 x
  have eq (x : E k) := pair_eq P H hm h₈ (CenterBlocks.mem P he x)
  have ht := H.allowed.resolve_right hm.ne'
  refine BlockDegree.of_lower P he hh.1 hz hε (fun x _ j hj => ?_) (fun x hx j hj => ?_)
  · rw [hj.2.2.2.1,eq x,CenterBlocks.cubic_zero hm hg.valid ht (Packets.rapid (hr x) 0 _),
      zero_div,abs_zero]
    exact hε
  let f := packetSum e x 0 m
  have hf : rapidWave f := Packets.rapid (hr x) 0 _
  have hu : f ∈ MeridianSpan v M h m (h^9) :=
    BandRank.member P ha (CenterBlocks.mem P he x) 0 m
  have hn : 2*(bracket f f).re = 1 := by
    rw [← HarmonicBlock.mass (hr x) hf 0 m,← eq x,CenterBlocks.norm_sq P.S he,hx,one_pow]
  obtain ⟨b,hb,hl⟩ := hp _ hu hn
  rw [(hg.real hf).unique hb (fourth P H hm h₈ he hg hf (eq x) hj)] at hl
  linarith [Real.rpow_pos_of_pos hh.1 9]

lemma low (hv : Calibrated v) (hM : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (hs : SeparateDegrees v M) (hl : LowMeridian v M L) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (n m : ℕ) (σ : Bool), (n:ℝ) ≤ h^(-1/3:ℝ) →
      |L h n m σ| ≤ h^9 → ∀ A, (0:ℝ) ∈ A → (∀ a ∈ A, |a| ≤ h^9) →
      ∀ ε ≥ (0:ℝ), Ready v M h A ε := by
  obtain ⟨c,hc,hl⟩ := hl
  have hz := Azimuth.small.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 9))
  rw [Real.zero_rpow (by norm_num : (9:ℝ) ≠ 0)] at hz
  filter_upwards [hl,Quartic.low hv hM ht hw hs,hz.eventually (gt_mem_nhds hc),
    BandRank.slices hw (fun _ => hs), MeanWindow.level_law hw] with h hi he hh hq hw' n m σ hn ha A hA hB ε hε
  obtain ⟨hm,hg,_⟩ := he n m σ hn ha
  obtain ⟨q,H⟩ := hq
  obtain ⟨a,b,D⟩ := hw'
  obtain ⟨u,hu⟩ := (D.1 n m σ).1
  have eq := H.only m (.inl ht) _ (ha.trans
    (pow_le_pow_of_le_one H.small.1.le H.small.2 (by decide))) u hu
  subst q
  obtain ⟨S,hS⟩ := Meridian.scale hv.1
  apply positive ⟨S,hS,fun _ => hg.valid⟩ H hm hB hA hε hg
  intro f hf h₀
  obtain ⟨Q,hQ,hc⟩ := (hi n m σ hn ha).2 _ hf h₀
  exact ⟨Q,hQ,hh.le.trans hc⟩

end Corner.SmallRoot
