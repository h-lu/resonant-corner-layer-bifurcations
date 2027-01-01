module
public import Resonant.FibreModel.Degree
public import Resonant.SmallRoot.Low
public import Resonant.SmallRoot.Positive
public import Resonant.SmallRoot.Zero
public import Resonant.SmallRoot.Meridian

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.SmallRoot.Low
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

lemma axial_fourth (P : Packets.System v (single M) h) (H : Slice v M h m) (hm : 0 < m)
    (ha : ∀ a ∈ A, |a| ≤ h^8) (he : MFrame v (single M) h A e)
    (hg : Quartic.Allowed v M h m) (hf : rapidWave f) (hx : packetSum e x = pair 0 m f)
    (hj : AxialModelCoefficients v (single M) h e x Z) : AxialRealQuartic v M h m f (2*Z 4) := by
  have ht := H.allowed.resolve_right hm.ne'
  obtain ⟨Y,hY,hb⟩ := hj.2.2.2.2
  have hi (j : ℕ) (hne : j ≠ m) (hgap : Quartic.Gap v M h j) :=
    CenterBlocks.axial_component_inverse (i := (0:Fin 1)) (m := j) P he hY (Or.inl ht)
      (fun i => BandRank.active P H ha (CenterBlocks.column P he i)
        (show (j:ℤ).natAbs ≠ m by simpa)) hgap
  have h₁ := hi 0 (by omega) hg.zero
  have h₂ := hi (2*m) (by omega) hg.twice
  rw [hx,Nat.cast_zero,CenterBlocks.axial_factor_zero hm] at h₁
  rw [hx,CenterBlocks.axial_factor_twice hm] at h₂
  obtain ⟨hk,hw⟩ := Quartic.axial_sources hg.valid hf
  obtain ⟨a,ha,_⟩ := Quartic.pairing hg.calibration hg.valid hg.zero.regular hk
  have h₃ := CenterBlocks.double ((P.bound 0).data P.matchProfile 0) hk h₁ ha
  have h₄ := Quartic.real_value ((P.bound 0).data P.matchProfile (2*m)) hw h₂
  refine ⟨a,_,ha,⟨_,h₂,h₄⟩,?_⟩
  rw [hx,CenterBlocks.axial_pair_three P.S hg.valid ht hf hY.1,h₃,
    ← Quartic.bracket_conj hw h₂.1,Complex.conj_re] at hb
  linarith
end Corner.SmallRoot

-- Fibre-weighted version of Resonant.SmallRoot.Positive
namespace Corner.SmallRoot
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open CenterRank (single)
open BandRank (Slice box)
open BlockDegree (AxialReady Narrow Enough)
open Away (Regime)
open Centers (admissible)
variable {k n m j p : ℕ} {x y : E k} {a b c h t ε K J T S δ ρ C : ℝ}
  {v : Normal} {M : Cylinder} {A : Set ℝ} {L : Levels} {ψ : Traveling} {σ : Bool}
  {e : Fin k → Packet 1} {u w z : Packet 1} {l : ℤ} {f g : Wave} {α β : ℂ}
  {ι : Type} {R : Regime ι} {Z : ℕ → ℝ}
open HarmonicBlock

lemma axial_positive (P : Packets.System v (single M) h) (H : Slice v M h m) (hm : 0 < m)
    (ha : ∀ a ∈ A, |a| ≤ h^9) (hz : (0:ℝ) ∈ A) (hε : 0 ≤ ε)
    (hg : Quartic.Allowed v M h m)
    (hp : ∀ f ∈ MeridianSpan v M h m (h^9), 2*(bracket f f).re = 1 →
      ∃ a, AxialRealQuartic v M h m f a ∧ h^(9:ℝ) ≤ a) : AxialReady v M h A ε := by
  have hh := H.small
  have h₈ : ∀ a ∈ A, |a| ≤ h^8 := fun a he =>
    (ha a he).trans (pow_le_pow_of_le_one hh.1.le hh.2 (by decide))
  obtain ⟨k,_,hc⟩ := BandRank.count P (q := fun _ => m) (fun _ => H) h₈
  obtain ⟨e,he,_⟩ := PacketFrame.basis P hc
  have hr (x : E k) := Packets.combination he.2.1 x
  have eq (x : E k) := pair_eq P H hm h₈ (CenterBlocks.mem P he x)
  have ht := H.allowed.resolve_right hm.ne'
  refine BlockDegree.axial_of_lower P he hh.1 hz hε (fun x _ j hj => ?_) (fun x hx j hj => ?_)
  · rw [hj.2.2.2.1,eq x,CenterBlocks.axial_cubic_zero hm hg.valid ht (Packets.rapid (hr x) 0 _),
      zero_div,abs_zero]
    exact hε
  let f := packetSum e x 0 m
  have hf : rapidWave f := Packets.rapid (hr x) 0 _
  have hu : f ∈ MeridianSpan v M h m (h^9) :=
    BandRank.member P ha (CenterBlocks.mem P he x) 0 m
  have hn : 2*(bracket f f).re = 1 := by
    rw [← HarmonicBlock.mass (hr x) hf 0 m,← eq x,CenterBlocks.norm_sq P.S he,hx,one_pow]
  obtain ⟨b,hb,hl⟩ := hp _ hu hn
  rw [(hg.axial_real hf).unique hb (axial_fourth P H hm h₈ he hg hf (eq x) hj)] at hl
  linarith [Real.rpow_pos_of_pos hh.1 9]
end Corner.SmallRoot

-- Fibre-weighted version of Resonant.SmallRoot.Zero
namespace Corner.SmallRoot
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open CenterRank (single)
open BandRank (Slice box)
open BlockDegree (AxialReady Narrow Enough)
open Away (Regime)
open Centers (admissible)
variable {k n m j p : ℕ} {x y : E k} {a b c h t ε K J T S δ ρ C : ℝ}
  {v : Normal} {M : Cylinder} {A : Set ℝ} {L : Levels} {ψ : Traveling} {σ : Bool}
  {e : Fin k → Packet 1} {u w z : Packet 1} {l : ℤ} {f g : Wave} {α β : ℂ}
  {ι : Type} {R : Regime ι} {Z : ℕ → ℝ}

def AxialOscillates (M : Cylinder) (L : Levels) (ψ : Traveling) :=
  ∀ K : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n σ, |L h n 0 σ| ≤ h^9 →
    CubicDecay.AxialBound M h (ψ h n 0) (h^K)

lemma axial_one (H : CenterRank.Selected v M L ψ h n 0 A) (hz : (0:ℝ) ∈ A)
    (hε : 0 ≤ ε) (hb : CubicDecay.AxialBound M h (ψ h n 0) ε)
    (hp : h^(9:ℝ) ≤ b/4)
    (hq : ∀ α, ∃ Q, AxialOneQuartic v M h (ψ h n 0) α Q ∧ |Q-b*‖α‖^4| ≤ b/2*‖α‖^4) :
    AxialReady v M h A ε := by
  obtain ⟨P⟩ := H.system
  obtain ⟨e,he,_⟩ := PacketFrame.basis P H.one_count
  refine BlockDegree.axial_of_lower P he H.cc.valid.hp hz hε (fun x hx j hj => ?_) (fun x hx j hj => ?_)
  · obtain ⟨α,ha,h₃,_⟩ := CenterBlocks.axial_plane_coefficients H he hj
    have hα : ‖α‖ ≤ 1 := by nlinarith [norm_nonneg x]
    rw [h₃,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans
      ((Complex.abs_re_le_norm _).trans (hb _ hα))
  obtain ⟨α,ha,_,hu⟩ := CenterBlocks.axial_plane_coefficients H he hj
  obtain ⟨Q,hQ,hc⟩ := hq α
  rw [(H.cc.axial_one α).unique hQ hu] at hc
  have he := CenterBlocks.formula ha hc
  rw [hx,one_pow] at he
  linarith [abs_le.mp he]

lemma axial_zero (hv : Calibrated v) (hM : ModelSmooth M) (hw : Waves v M L ψ)
    (hs : MeanWindow.Separate v M) (ho : AxialOnePair v M L ψ) (hd : AxialOscillates M L ψ)
    (hT : 10 ≤ T) (K : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n σ, |L h n 0 σ| ≤ h^(T+1) → AxialReady v M h (box h T) (h^K) := by
  obtain ⟨b,⟨_,_,_,_,_,hb⟩,hq⟩ := ho
  obtain ⟨δ,hδ,he⟩ := hq (b/2) (by positivity)
  have hz := Azimuth.small.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 9))
  rw [Real.zero_rpow (by norm_num : (9:ℝ) ≠ 0)] at hz
  filter_upwards [he,hz.eventually (Iic_mem_nhds (show 0 < b/4 by positivity)),
    hd K,Quartic.momentum hv.a_pos hM hw hδ,Azimuth.small.eventually (Iic_mem_nhds hδ),
    pairs hv hM hw hs hT,eventually_mem_nhdsWithin,Azimuth.small.eventually (Iic_mem_nhds one_pos)]
    with h hi h₀ ht hm hh hr hp h₁ n σ ha
  change 0 < h at hp
  have h₉ := ninth ⟨hp,h₁⟩ hT ha
  have step : h^9 ≤ δ*h := (pow_le_pow_of_le_one hp.le h₁ (by decide : 2 ≤ 9)).trans
    (by nlinarith)
  have hv := (hm n σ (h₉.trans step)).2
  have H := hr _ _ σ (.inr rfl) hv ha
  refine axial_one H (abs_le.mp (by rw [abs_zero]; positivity)) (Real.rpow_nonneg hp.le _)
    (ht _ σ h₉) h₀ (hi _ H.cc.index fun τ => ?_)
  exact ((abs_le.mpr (H.included τ)).trans (power ⟨hp,h₁⟩ hT)).trans step
end Corner.SmallRoot

-- Fibre-weighted version of Resonant.SmallRoot.Meridian
namespace Corner.SmallRoot
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open CenterRank (single)
open BandRank (Slice box)
open BlockDegree (AxialReady Narrow AxialEnough)
open Away (Regime)
open Centers (admissible)
variable {k n m j p : ℕ} {x y : E k} {a b c h t ε K J T S δ ρ C : ℝ}
  {v : Normal} {M : Cylinder} {A : Set ℝ} {L : Levels} {ψ : Traveling} {σ : Bool}
  {e : Fin k → Packet 1} {u w z : Packet 1} {l : ℤ} {f g : Wave} {α β : ℂ}
  {ι : Type} {R : Regime ι} {Z : ℕ → ℝ}

def AxialAngular (v : Normal) (M : Cylinder) (L : Levels) :=
  ∀ R : Regime ℝ, R.l.NeBot → SlowScale.Decides R → ∀ T, Narrow R v M T →
    ∀ K : ℝ, ∀ᶠ i in R.l, ∀ n m σ, 0 < m → |L (R.h i) n m σ| ≤ R.h i ^ T →
      (∃ u, MMode v (single M) (R.h i) (L (R.h i) n m σ) u) →
        AxialReady v M (R.h i) (box (R.h i) T) (R.h i ^ K)

lemma axial_enough (hv : Calibrated v) (hM : ModelSmooth M) (hw : Waves v M L ψ)
    (hs : MeanWindow.Separate v M) (ho : AxialOnePair v M L ψ) (hd : AxialOscillates M L ψ)
    (hg : M.toroidal = true → AxialAngular v M L) : AxialEnough v M := by
  intro R hn hdec T hT K
  have ht : ∀ᶠ i in R.l, M.toroidal = true → ∀ n m σ, 0 < m →
      |L (R.h i) n m σ| ≤ R.h i ^ T →
      (∃ u, MMode v (single M) (R.h i) (L (R.h i) n m σ) u) →
      AxialReady v M (R.h i) (box (R.h i) T) (R.h i ^ K) := by
    by_cases h : M.toroidal = true
    · exact (hg h R hn hdec T hT K).mono fun i hi _ => hi
    exact Eventually.of_forall fun i he => (h he).elim
  filter_upwards [FieldEnergy.systems (𝓜 := single M) hv (fun _ => hM) R, R.pos,
    R.down.eventually (Azimuth.exact_levels hv hM hw.1),
    R.down.eventually (axial_zero hv hM hw hs ho hd hT.large K),hT.flat (T+1),ht]
    with i hi hp he h₀ hf hu
  by_cases h : ∃ a ∈ box (R.h i) T, ∃ u, MMode v (single M) (R.h i) a u
  · obtain ⟨a,ha,u,hm⟩ := h
    obtain ⟨j,m,_,had,f,he'⟩ := PacketSpace.hit hi.some hm
    obtain ⟨n,σ,rfl⟩ := he.covers _ _ _ he'
    rcases Nat.eq_zero_or_pos m.natAbs with ht|ht
    · rw [ht] at ha hm
      exact h₀ n σ (hf _ _ hm (abs_le.mpr ha))
    exact hu (had.resolve_right ht.ne') _ _ σ ht (abs_le.mpr ha) ⟨u,hm⟩
  exact BlockDegree.axial_empty hi.some hp (abs_le.mp (by rw [abs_zero]; positivity))
    (Real.rpow_nonneg hp.le _) (fun a ha u hu => h ⟨a,ha,u,hu⟩)
variable {d : Data 2} {D : Set (E 2)} {c₀ : ℝ} {W : Scale} {B : RaySeries.Terms}
end Corner.SmallRoot
