module
public import Resonant.FibreModel.SlowSign
public import Resonant.SpinZero.Average
public import Resonant.SpinZero.Slow
public import Resonant.SpinZero.High
public import Resonant.SpinDegree.Ready
public import Resonant.SpinCenter.Rates
public import Resonant.SpinCenter.Link

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.SpinZero.Average
namespace Corner.SpinZero
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open Away (Regime)
open CubicDecay
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ : ℝ} {n m j : ℕ} {σ : Bool}
  {ι : Type} {R : Regime ι} {N : ι → ℕ}

lemma axial_along (H : SlowDemod.Family v M L ψ c C)
    (hw : SlowDemod.Window R v M L c N (fun _ => 0)) (ha : 0 < a)
    (he : ∀ᶠ i in R.l, a ≤ R.h i * N i) (K : ℝ) :
    ∀ᶠ i in R.l, AxialBound M (R.h i) (ψ (R.h i) (N i) 0) (R.h i ^ K) := by
  obtain ⟨d,hd⟩ := exists_nat_gt K
  have hf := SlowDemod.slow H hw
  have hg := (hf.mul hf).axial_source H.smooth
  have hh : ∀ᶠ i in R.l, a ≤ R.h i * ((3*N i:ℕ):ℝ) := by
    filter_upwards [he,R.pos] with i hi hp
    exact hi.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : N i ≤ 3*N i)) hp.le)
  obtain ⟨U,hU,h₁⟩ := estimate (N := N) hf.conjugate hg ha he d
  obtain ⟨V,hV,h₂⟩ := estimate (N := fun i => 3*N i) hf hg ha hh d
  filter_upwards [h₁,h₂,R.pos,R.down.eventually (CubicDecay.absorb (8*(U+V)) hd),
    R.down.eventually (Strip.valid H.smooth),SlowDemod.frames H hw] with i hu hv hp hb ht he'
  have hl := pow_nonneg hp.le d
  simp only [SlowDemod.envelope,SlowDemod.wave] at hu hv
  rw [← axial_one,tone_cancel] at hu
  rw [← axial_three,tone_cancel] at hv
  intro α hα
  apply le_trans _ hb
  rw [mul_assoc]
  exact axial_real_bound ht he'.1 hα
    (hv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU.le) hl))
    (hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV.le) hl))

lemma axial_oscillates (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) : SmallRoot.AxialOscillates M L ψ := by
  obtain ⟨c,C,H⟩ := SlowDemod.family hv hm ht hw
  let R := regime L
  have he := R.down.eventually (Quartic.momentum hv.a_pos hm hw one_pos)
  have hp : ∀ᶠ i in R.l, Real.sqrt (v.a/2) ≤ meridianK M i.h i.n ∧ High i.h i.n := by
    filter_upwards [he,R.scale] with i hi hs
    apply hi i.n i.σ
    rw [one_mul]
    exact i.hit.trans (by simpa only [R,regime,pow_one] using
      pow_le_pow_of_le_one hs.1.le hs.2 (by decide : 1 ≤ 9))
  have hn : SlowDemod.Window R v M L c Sample.n (fun _ => 0) := by
    filter_upwards [hp,R.down.eventually (Azimuth.small_pow (k := 9) (by decide) H.pos)]
      with i hi hg
    exact ⟨Quartic.zero_near (i.hit.trans hg.le),hi.2⟩
  have hb : ∀ᶠ i in R.l, Real.sqrt (v.a/2)/M.ρ ≤ R.h i * i.n := by
    filter_upwards [hp] with i hi
    rw [div_le_iff₀ hm.1]
    exact hi.1.trans_eq (by change i.h*M.ρ*i.n = i.h*i.n*M.ρ; ring)
  intro K
  have ha := div_pos (Real.sqrt_pos.mpr (half_pos hv.a_pos)) hm.1
  filter_upwards [eventually_comap.mp (axial_along H hn ha hb K)] with h hh n σ he'
  exact hh ⟨h,n,σ,he'⟩ rfl
end Corner.SpinZero

-- Fibre-weighted version of Resonant.SpinZero.Slow
namespace Corner.SpinZero
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open Away (Regime)
open CubicDecay
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ : ℝ} {n m j : ℕ} {σ : Bool}
  {ι : Type} {R : Regime ι} {N : ι → ℕ}

lemma axial_low (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (hs : SeparateDegrees v M) (hp : SlowSpan.AxialPositive v M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (n m : ℕ) σ, 0 < m → (n:ℝ) ≤ (h/2)^(-1/3:ℝ) →
      |L h n m σ| ≤ h^9 → ∀ A, (0:ℝ) ∈ A → (∀ a ∈ A, |a| ≤ h^9) →
      ∀ ε ≥ (0:ℝ), BlockDegree.AxialReady v M h A ε := by
  obtain ⟨c,hc,hl⟩ := hp
  have hz := Azimuth.small.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 9))
  rw [Real.zero_rpow (by norm_num : (9:ℝ) ≠ 0)] at hz
  filter_upwards [hl,center ht hw,hz.eventually (gt_mem_nhds hc),
    BandRank.slices hw (fun _ => hs),hw.1,Strip.valid hm,SlowSpan.tiny]
    with h hi he hh hq ho hd hz n m σ hpos hn ha A hA hB ε hε
  obtain ⟨q,H⟩ := hq
  obtain ⟨u,hu⟩ := (ho n m σ).1
  have eq := H.only m (.inl ht) _ (Quartic.ninth H.small ha) u hu
  subst q
  have gap (j : ℕ) (hj : j ≠ m) : Quartic.Gap v M h j :=
    fun _ f hf => lt_of_not_ge fun hg => hj (H.only _ (.inl ht) _ hg f hf)
  have hg : Quartic.Allowed v M h m := ⟨hv,hd,gap 0 (by omega),gap (2*m) (by omega)⟩
  obtain ⟨S,hS⟩ := Meridian.scale hv.1
  apply SmallRoot.axial_positive ⟨S,hS,fun _ => hg.valid⟩ H hpos hB hA hε hg
  intro f hf h₀
  obtain ⟨Q,hQ,_⟩ := hg.axial_real (Quartic.span_rapid hf)
  have hb := he n m σ hn ha
  exact ⟨Q,hQ,hh.le.trans (hi m hg hb f (SlowSpan.inclusion hb hz hf) h₀ Q hQ)⟩
end Corner.SpinZero

-- Fibre-weighted version of Resonant.SpinZero.High
namespace Corner.SpinZero
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open Away (Regime)
open CubicDecay
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ : ℝ} {n m j : ℕ} {σ : Bool}
  {ι : Type} {R : Regime ι} {N : ι → ℕ}
open BandRank (box)
open BlockDegree (Narrow AxialReady AxialEnough)
open CenterRank (single)
variable {J : ι → ℕ}

def AxialHighReady (v : Normal) (M : Cylinder) (L : Levels) :=
  ∀ {ι : Type} (R : Regime ι) [R.l.NeBot] (N J : ι → ℕ), Hit R L N J → ∀ T, 10 ≤ T →
    ∀ K : ℝ, ∀ᶠ i in R.l, AxialReady v M (R.h i) (box (R.h i) T) (R.h i ^ K)

lemma axial_angular (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (hs : SeparateDegrees v M) (hp : SlowSpan.AxialPositive v M)
    (hh : AxialHighReady v M L) : SmallRoot.AxialAngular v M L := by
  intro R _ _ T hT K
  let D := samples R v M L T
  have he : ∀ᶠ i in D.l, AxialReady v M (D.h i) (box (D.h i) T) (D.h i ^ K) := by
    rcases D.l.eq_or_neBot with h|h
    · rw [h]; exact eventually_bot
    exact hh D _ _ (hits ht hw hT) T hT.large K
  filter_upwards [eventually_comap.mp he, R.down.eventually (axial_low hv hm ht hw hs hp),R.scale]
    with i hi hl hs' n m σ hm' ha hu
  by_cases hz : (n:ℝ) ≤ (R.h i/2)^(-1/3:ℝ)
  · have h₉ := SmallRoot.power hs' hT.large
    exact hl _ _ σ hm' hz (ha.trans h₉) _ (abs_le.mp (by rw [abs_zero]; exact Real.rpow_nonneg hs'.1.le _))
      (fun a he' => (abs_le.mpr he').trans h₉) _ (Real.rpow_nonneg hs'.1.le _)
  exact hi ⟨i,n,m,σ,hm',(not_le.mp hz).le,ha,hu⟩ rfl

lemma axial_enough (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (hs : SeparateDegrees v M) (ho : AxialOnePair v M L ψ)
    (hp : SlowSpan.AxialPositive v M) (hh : AxialHighReady v M L) : AxialEnough v M :=
  SmallRoot.axial_enough hv hm hw (fun _ => hs) ho (axial_oscillates hv hm ht hw)
    (fun _ => axial_angular hv hm ht hw hs hp hh)
end Corner.SpinZero

-- Fibre-weighted version of Resonant.SpinDegree.Ready
namespace Corner.SpinDegree
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open Away (Regime)
open CubicDecay
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ : ℝ} {n m j : ℕ} {σ : Bool}
  {ι : Type} {R : Regime ι} {N : ι → ℕ}
open BandRank (box)
open BlockDegree (Narrow AxialReady Enough)
open CenterRank (single)
variable {J : ι → ℕ}
open PairCubic PairAxes
variable {D : PairAxes.Two} {z : E 4} {x y : E 2} {B : ℝ} {A : Set ℝ}
  {α β : ℂ} {e : Fin 4 → Packet 1}

def AxialFits (v : Normal) (M : Cylinder) (ψ : Traveling) (h : ℝ) (n m : ℕ) (B C ε : ℝ) :=
  ∀ α β : ℂ, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 → ∀ Q,
    AxialRealQuartic v M h m (twoWave (ψ h n m) α β) Q → |Q-quartic B C α β| ≤ ε

lemma axial_ready (H : CenterRank.Selected v M L ψ h n m A) (hm : 0 < m)
    (hB : 4*h^(9:ℝ) ≤ B) (hC : 4*h^(9:ℝ) ≤ |B+C|) (hε : 0 ≤ ε)
    (hf : AxialFits v M ψ h n m B C ε) : AxialReady v M h A ε := by
  obtain ⟨P⟩ := H.system
  obtain ⟨e,he,_⟩ := PacketFrame.basis P (H.two_count hm)
  obtain ⟨D,hd⟩ := PairAxes.axes H hm he
  refine ⟨4,e,energy D B C,he,alive D H.cc.valid.hp hB hC,?_⟩
  intro z hz J hJ
  obtain ⟨α,β,hz',hu,hv⟩ := hd z
  have hq := CenterBlocks.axial_torus_fourth H hm he (Quartic.two H.cc.frame.1 α β) hz' hJ
  have hα : ‖α‖ ≤ 1 := by nlinarith [(D.bound₁ z).trans hz,norm_nonneg (D.fst z)]
  have hβ : ‖β‖ ≤ 1 := by nlinarith [(D.bound₂ z).trans hz,norm_nonneg (D.snd z)]
  have hh := hf α β hα hβ _ hq
  rw [← energy_eq hu hv,← mul_sub,abs_mul,abs_of_pos two_pos] at hh
  rw [(CenterBlocks.axial_torus_coefficients H hm he hJ).1,abs_zero]
  exact ⟨hε,by linarith⟩
end Corner.SpinDegree

-- Fibre-weighted version of Resonant.SpinCenter.Rates
namespace Corner.SpinCenter
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open Away (Regime)
open CubicDecay
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ : ℝ} {n m j : ℕ} {σ : Bool}
  {ι : Type} {R : Regime ι} {N : ι → ℕ}
open BandRank (box)
open BlockDegree (Narrow Ready Enough)
open CenterRank (single)
variable {J : ι → ℕ}
open SpinZero (Hit)
open Centers (energy energy_eq)
open Away (Cost Rate)
variable {s x y r B A : ℝ} {f : Line} {W V : ι → ℝ}

def AxialValues (v : Normal) (M : Cylinder) (ψ : Traveling) (t : ℝ) (n m : ℕ) (α β : ℂ) (Q : ℝ) :=
  AxialRealQuartic v M t m (twoWave (ψ t n m) α β) Q

lemma Anchor.axial_main (G : Anchor R L N J W) (hi : AxialInteraction v M L ψ)
    (K : ℝ) : ∀ᶠ i in R.l, ∃ B C : ℝ,
      4*R.h i^(9:ℝ) ≤ B ∧ 4*R.h i^(9:ℝ) ≤ |B+C| ∧
      ∀ α β : ℂ, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 → ∃ Q,
        AxialValues v M ψ (W i) (N i) (J i) α β Q ∧
        2*|Q-quartic B C α β| ≤ R.h i^K := by
  obtain ⟨b,hb,c,hc,B,C,hgap,hlim,herr,_⟩ := hi
  obtain ⟨_,_,_,_,_,hb⟩ := hb
  obtain ⟨j,hj⟩ := exists_nat_gt (max K 0)
  obtain ⟨a,ha,he⟩ := herr j ((le_max_right _ _).trans_lt hj)
  have hd := R.rpow (by norm_num : (0:ℝ)<9)
  filter_upwards [G.center,G.down.eventually hgap,G.down.eventually (hlim _ (half_pos hb)),
    G.down.eventually he,G.gap hc,G.absorb ha ((le_max_left _ _).trans_lt hj),
    G.down.eventually eventually_mem_nhdsWithin,hd.eventually (ge_mem_nhds (by positivity : 0 < b/8))] with i hh h₁ h₂ h₃ hg hu hp hv
  refine ⟨B _ _ _,C _ _ _,?_,hg.trans (h₁ _ _ hh).2.1,?_⟩
  · linarith [(abs_le.mp (h₂ _ _ hh)).1]
  intro α β hα hβ
  obtain ⟨Q,hQ,hx⟩ := h₃ _ _ hh α β
  refine ⟨Q,hQ,le_trans (mul_le_mul_of_nonneg_left hx zero_le_two) ?_⟩
  rw [Real.rpow_natCast]
  change 0 < W i at hp
  apply le_trans _ hu
  gcongr
  linarith
end Corner.SpinCenter

-- Fibre-weighted version of Resonant.SpinCenter.Link
namespace Corner.SpinCenter
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open Away (Regime)
open CubicDecay
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ : ℝ} {n m j : ℕ} {σ : Bool}
  {ι : Type} {R : Regime ι} {N : ι → ℕ}
open BandRank (box)
open BlockDegree (Narrow AxialReady Enough)
open CenterRank (single)
variable {J : ι → ℕ}
open SpinZero (Hit)
open Centers (energy energy_eq)
open Away (Cost Rate)
variable {s x y r B A : ℝ} {f : Line} {W V : ι → ℝ}

def AxialClose (R : Regime ι) (v : Normal) (M : Cylinder) (ψ : Traveling)
    (N J : ι → ℕ) (W : ι → ℝ) :=
  ∀ K : ℝ, ∀ᶠ i in R.l, ∀ α β : ℂ, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 → ∀ Q Q',
    AxialValues v M ψ (R.h i) (N i) (J i) α β Q →
    AxialValues v M ψ (W i) (N i) (J i) α β Q' → |Q-Q'| ≤ R.h i ^ K

lemma Anchor.axial_ready (H : Hit R L N J) (G : Anchor R L N J W)
    (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (hs : SeparateDegrees v M) (hi : AxialInteraction v M L ψ)
    (hc : AxialClose R v M ψ N J W) (hT : 10 ≤ T) (K : ℝ) :
    ∀ᶠ i in R.l, AxialReady v M (R.h i) (box (R.h i) T) (R.h i ^ K) := by
  filter_upwards [H.high,H.selected hv hm ht hw hs hT,G.axial_main hi K,hc (K+1),R.pos,
    R.zero.eventually (ge_mem_nhds (half_pos one_pos))] with i hh he hg hf hp hl
  obtain ⟨B,C,hB,hC,hq⟩ := hg
  refine SpinDegree.axial_ready he hh.1 hB hC (by positivity) ?_
  intro α β hα hβ Q hQ
  obtain ⟨Q',hQ',he'⟩ := hq α β hα hβ
  have hm' := hf α β hα hβ Q Q' hQ hQ'
  rw [Real.rpow_add_one hp.ne'] at hm'
  linarith only [hm',he',abs_sub_le Q Q' (quartic B C α β),
    mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hp.le K)]

lemma axial_high (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (hs : SeparateDegrees v M) (hi : AxialInteraction v M L ψ)
    (hc : ∀ {ι : Type} (R : Regime ι) [R.l.NeBot] (N J : ι → ℕ) (W : ι → ℝ),
      Hit R L N J → Anchor R L N J W → AxialClose R v M ψ N J W) : SpinZero.AxialHighReady v M L := by
  intro ι R _ N J H T hT K
  obtain ⟨W,G⟩ := anchor hv ht hw H
  exact G.axial_ready H hv hm ht hw hs hi (hc R N J W H G) hT K
end Corner.SpinCenter
