module
public import Resonant.FibreShape.Remainder
public import Resonant.InverseSquare.Block
public import Resonant.ShapeGraph.Block
public import Resonant.ShapeExpansion.Window
public import Resonant.ShapeExpansion.Expansion
public import Resonant.ShapeExpansion.Local
public import Resonant.ShapeExpansion.Bounds
public import Resonant.ShapeExpansion.Package

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.InverseSquare.Block
namespace Corner.InverseSquare
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers Azimuth
variable {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
variable {H : Family}
variable {Y : ℝ → Cylinder} {W : ℝ → Traveling} {P : Revolution}

theorem axial_separate (hv : Calibrated v) (hi : ShapeInterval P.I K)
    (hm : ∀ ρ ∈ K, AxialTorusModel v P ρ (Y ρ) ∧ Waves v (Y ρ) (U ρ) (W ρ))
    (hs : ShapeCenters v K U) :
    ∀ᵐ ρ ∂volume, ρ ∈ K → SeparateDegrees v (Y ρ) := by
  obtain ⟨_,a,b,hab,rfl⟩ := hi
  have hp : Icc a b ⊆ Ioi 0 := by
    intro ρ hρ
    have ht := (hm ρ hρ).1
    rw [mem_Ioi,← ht.2.2.1]
    exact ht.1.1
  obtain ⟨H,j,C,R⟩ := roots hv.2.2.2.2.1 hp measurableSet_Icc hs
  obtain ⟨d,hd⟩ := R.expand (hp (left_mem_Icc.mpr hab.le)) hv.2.2.2.2.1
  filter_upwards [sparse hd] with ρ hx hρ
  obtain ⟨hy,hw⟩ := hm ρ hρ
  have he := hy.2.2.1
  exact Sparse.separate (H := H) (d := d) R (by rw [he]; exact hx hρ)
    hv hy.1 hy.2.1 (by rwa [he]) (ψ := W ρ) (by rwa [he])
end Corner.InverseSquare

-- Fibre-weighted version of Resonant.ShapeGraph.Block
namespace Corner.ShapeGraph
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers
variable {K : Set ℝ} {H : Line} {U : ℝ → Levels} {Y : ℝ → Cylinder}
  {W : ℝ → Traveling} {P : Revolution} {σ τ : Bool} {l k d q : ℕ} {z u w : ℝ}
variable {J D : Set ℝ}

lemma axial_graphs (hv : Calibrated v) (hi : ShapeInterval P.I K)
    (hm : ∀ x ∈ K, AxialTorusModel v P x (Y x))
    (hz : ∀ x ∈ K, betaZero v (Y x) = 0) (hb : ShapeBounds v K Y U W) : Graphs v.a K U := by
  obtain ⟨_,a,b,hab,rfl⟩ := hi
  obtain ⟨r,C,ε,R⟩ := uniform hv.2.2.2.2.1 isCompact_Icc
    (fun x hx => (hm x hx).2.1) (fun x hx => (hm x hx).2.2.1) hz hb
  have h := hm a (left_mem_Icc.mpr hab.le)
  exact R.graphs (h.2.2.1 ▸ h.1.1) hab.le

lemma axial_centers (hv : Calibrated v) (hi : ShapeInterval P.I K)
    (hm : ∀ x ∈ K, AxialTorusModel v P x (Y x))
    (hz : ∀ x ∈ K, betaZero v (Y x) = 0) (hb : ShapeBounds v K Y U W)
    (hs : HighTrace K U) : ShapeCenters v K U := by
  have hg := axial_graphs hv hi hm hz hb
  obtain ⟨_,a,b,hab,rfl⟩ := hi
  have h := hm a (left_mem_Icc.mpr hab.le)
  exact hg.centers (h.2.2.1 ▸ h.1.1) hv.2.2.2.2.1 hs
end Corner.ShapeGraph

-- Fibre-weighted version of Resonant.ShapeExpansion.Window
namespace Corner.ShapeExpansion
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (AxialReady)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : AxialBlock v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}
open ShapeOrbit (observe)
open ShapeRead (Estimate)
open ShapeTruncate (axial_remainder)
variable {k J : ℕ}

structure AxialIndex (B : AxialBlock v P) (I : Set ℝ) (c : ℝ) where
  ρ : ℝ
  h : ℝ
  n : ℕ
  m : ℕ
  shape : ρ ∈ I
  near : NearEnergy v (B.Y ρ) (B.levels ρ) c h n m
  high : High h n

def axial_regime (B : AxialBlock v P) (I : Set ℝ) (c : ℝ) : Regime (AxialIndex B I c) :=
  ⟨comap AxialIndex.h (𝓝[>] 0),AxialIndex.h,tendsto_comap⟩

def AxialAll (B : AxialBlock v P) (I : Set ℝ) (c : ℝ) (f : ℝ → ℝ → ℕ → ℕ → Prop) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ I, ∀ n m, NearEnergy v (B.Y ρ) (B.levels ρ) c h n m →
    High h n → f ρ h n m

lemma axial_all {f : ℝ → ℝ → ℕ → ℕ → Prop}
    (h : ∀ᶠ a in (axial_regime B I c).l, f a.ρ a.h a.n a.m) : AxialAll B I c f := by
  filter_upwards [eventually_comap.mp h] with t ht ρ hr n m hn hm
  exact ht ⟨ρ,t,n,m,hr,hn,hm⟩ rfl

lemma axial_core (H : AxialReady B K S γ C ε) (hi : I ⊆ interior K) (hc : c ≤ γ/16) :
    Core v I γ AxialIndex.ρ (axial_regime B I c) AxialIndex.n AxialIndex.m :=
  ShapeZone.axial_core H (hi.trans interior_subset) hc (Eventually.of_forall AxialIndex.shape)
    (Eventually.of_forall AxialIndex.near) (Eventually.of_forall AxialIndex.high)

theorem axial_estimate (H : AxialReady B K S γ C ε) (hk : IsCompact I)
    (hi : I ⊆ interior K) (hc : c ≤ γ/16) (hZ : ShapePeel.AxialExpansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E)
    (i j k l J : ℕ) :
    ∃ b > 0, AxialAll B I c (fun ρ h n m =>
      Estimate (axial_remainder B U J ρ h n m) i j k l (b*(h/meridianK (B.Y ρ) h n)^(J+1))) := by
  obtain ⟨b,hb,he⟩ := ShapeTruncate.axial_short (axial_core H hi hc) hk hi H hZ ha i j k l (J+1)
  refine ⟨b,hb,axial_all ?_⟩
  filter_upwards [he,(axial_regime B I c).pos] with a ha' hh
  rw [ShapeTruncate.axial_match_remainder B ha.ground hh,step_eq hh.ne'] at ha'
  exact ha'
end Corner.ShapeExpansion

-- Fibre-weighted version of Resonant.ShapeExpansion.Expansion
namespace Corner.ShapeExpansion
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (AxialReady)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : AxialBlock v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}
open ShapeOrbit (observe)
open ShapeRead (Estimate)
open ShapeTruncate (axial_remainder)
variable {k J : ℕ}

theorem axial_expansion (B : AxialBlock v P) : TorusExpansion v (interior B.K) B.Y B.levels
    (ShapeFrame.axial_waves B) := by
  intro I hk hi
  obtain ⟨K,hK,h₁,h₂⟩ := exists_compact_between hk isOpen_interior hi
  obtain ⟨S,γ,C,ε,H⟩ := ShapeCount.axial_levels h₂ hK
  obtain ⟨Z,U,E,hZ,ha⟩ := ShapePeel.axial_series B
  refine ⟨γ/16,div_pos H.ground.pos (by norm_num),ShapeTransport.coeff U,
    ShapeTransport.bounds ha.amp isOpen_interior hk hi,?_⟩
  intro i j k l J
  obtain ⟨b,hb,he⟩ := axial_estimate H hk h₁ le_rfl hZ ha i j k l J
  refine ⟨b,hb,?_⟩
  filter_upwards [he] with h hh ρ hr n m hn hm
  have ht := hh ρ hr n m hn hm
  exact ⟨ht.valid.regular,ht.error⟩

lemma axial_first (H : AxialReady B K S γ C ε) (hk : IsCompact I)
    (hi : I ⊆ interior K) (hc : c ≤ γ/16) (i j k l : ℕ) :
    ∃ b > 0, AxialAll B I c (fun ρ h n m =>
      WaveError (fun z x => iteratedDeriv k (fun t => iteratedDeriv l (fun u =>
        demodulate n (ShapeFrame.axial_waves B (ρ*Real.exp u) (h*Real.exp t) n m) z x -
          (v.φ z:ℂ)) 0) 0) i j (b*h/meridianK (B.Y ρ) h n)) := by
  obtain ⟨Z,U,E,hZ,ha⟩ := ShapePeel.axial_series B
  obtain ⟨b,hb,he⟩ := axial_estimate H hk hi hc hZ ha i j k l 0
  refine ⟨b,hb,?_⟩
  filter_upwards [he] with h hh ρ hr n m hn hm
  have ht := hh ρ hr n m hn hm
  rw [ShapeTruncate.axial_constant,zero_add,pow_one,← mul_div_assoc] at ht
  exact ht.error
end Corner.ShapeExpansion

-- Fibre-weighted version of Resonant.ShapeExpansion.Local
namespace Corner.ShapeExpansion
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (AxialReady)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : AxialBlock v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}
open ShapeOrbit (observe)
open ShapeRead (Estimate)
open ShapeTruncate (remainder)
variable {k J : ℕ}

def axial_localWave (B : AxialBlock v P) (ρ h : ℝ) (n m : ℕ) (y : Plane) :=
  ShapeFrame.axial_waves B (ρ*Real.exp y.2) (h*Real.exp y.1) n m

lemma axial_regular (hr : 0 < ρ) (hh : 0 < h)
    (he : ContDiffAt ℝ ∞ (observe (axial_localWave B ρ h n m)) 0) (z x : ℝ) :
    ContDiffAt ℝ ∞ (fun w : Place => ShapeFrame.axial_waves B w.1 w.2.1 n m w.2.2.1 w.2.2.2)
      (ρ,h,z,x) := by
  have hv : ShapeRead.Valid (axial_localWave B ρ h n m) :=
    ⟨he,Eventually.of_forall fun _ => ShapeFrame.chosen_rapid ..⟩
  have hs : ContDiffAt ℝ ∞ (logs ρ h) (ρ,h,z,x) :=
    ((contDiffAt_snd.fst.div_const _).log (div_pos hh hh).ne').prodMk
      (((contDiffAt_fst.div_const _).log (div_pos hr hr).ne').prodMk contDiffAt_snd.snd)
  have ht : logs ρ h (ρ,h,z,x) = (0,0,z,x) := by
    simp [logs,div_self hh.ne',div_self hr.ne']
  have hg : ContDiffAt ℝ ∞ (ShapeRead.joint (axial_localWave B ρ h n m)) (logs ρ h (ρ,h,z,x)) :=
    ht.symm ▸ hv.regular z x
  apply (hg.comp _ hs).congr_of_eventuallyEq
  have hρ : ∀ᶠ w : Place in 𝓝 (ρ,h,z,x), 0 < w.1 :=
    continuousAt_fst.eventually (lt_mem_nhds hr)
  have ht' : ∀ᶠ w : Place in 𝓝 (ρ,h,z,x), 0 < w.2.1 :=
    continuousAt_snd.fst.eventually (lt_mem_nhds hh)
  filter_upwards [hρ,ht'] with w hw hu
  simp only [Function.comp_apply,logs,ShapeRead.joint,axial_localWave,Real.exp_log (div_pos hw hr),
    Real.exp_log (div_pos hu hh),mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hh.ne']

theorem axial_pair (H : AxialReady B K S γ C ε) (hk : IsCompact I)
    (hi : I ⊆ interior K) (hc : c ≤ γ/16) :
    AxialAll B I c (fun ρ h n m =>
      PairFrame v (B.Y ρ) (B.levels ρ) h n m (ShapeFrame.axial_waves B ρ h n m) ∧
      ∀ z x, ContDiffAt ℝ ∞ (fun w : Place => ShapeFrame.axial_waves B w.1 w.2.1 n m
        w.2.2.1 w.2.2.2) (ρ,h,z,x)) := by
  have h₀ := axial_core H hi hc
  have h₁ := h₀.zone (hi.trans interior_subset) H.ground.pos
  have hs := h₀.axial_control hk hi H (ShapeSelect.axial_leading H) _ (JetPull.Near.self ..) 0
  apply axial_all
  filter_upwards [h₁.axial_pair H,h₁.axial_pos H,(axial_regime B I c).pos,hs.reg] with a ha hr hh ht
  exact ⟨ha.1,axial_regular hr hh ht⟩
end Corner.ShapeExpansion

-- Fibre-weighted version of Resonant.ShapeExpansion.Bounds
namespace Corner.ShapeExpansion
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (AxialReady)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : AxialBlock v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}
open ShapeOrbit (observe)
open ShapeRead (Estimate)
open ShapeTruncate (remainder)
variable {k J : ℕ}

theorem axial_splitting (H : AxialReady B K S γ C ε) (hi : I ⊆ interior K) (hc : c ≤ γ/16)
    (r : ℝ) (hr : 0 < r) :
    ∃ b > 0, AxialAll B I c (fun ρ h n m =>
      |B.levels ρ h n m true - B.levels ρ h n m false| ≤ b*h^r) := by
  obtain ⟨j,hj⟩ := exists_nat_gt r
  have hp : 0 < j := by exact_mod_cast hr.trans hj
  have he := (axial_core H hi hc).zone (hi.trans interior_subset) H.ground.pos
  refine ⟨2,by norm_num,axial_all ?_⟩
  filter_upwards [ShapeSelect.axial_splitting_order H he hp,(axial_regime B I c).scale] with a ha hs
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hj.le

lemma axial_restrict (H : AxialReady B K S γ C ε) (hk : IsCompact I) (hi : I ⊆ K) :
    AxialReady B I S γ C ε :=
  ⟨⟨hk,hi.trans H.inside,H.interval,fun _ hr => H.point _ (hi hr)⟩,H.ground,H.pos,
    fun _ hc _ hr => H.law _ hc _ (hi hr)⟩

theorem axial_bounds (B : AxialBlock v P) : ShapeBounds v (interior B.K) B.Y B.levels
    (ShapeFrame.axial_waves B) := by
  intro I hk hi
  obtain ⟨K,hK,h₁,h₂⟩ := exists_compact_between hk isOpen_interior hi
  obtain ⟨S,γ,C,ε,H⟩ := ShapeCount.axial_levels h₂ hK
  obtain ⟨δ,hd,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (axial_pair H hk h₁ le_rfl)
  let e := min ε δ
  have he : 0 < e := lt_min H.interval.positive hd
  have L := (axial_restrict H hk (h₁.trans interior_subset)).shrink he (min_le_left ..)
  have hc : γ/16 ≤ γ/8 := by linarith only [H.ground.pos]
  refine ⟨γ/16,div_pos H.ground.pos (by norm_num),ShapeSpeed.majorant v S γ C C,
    lt_max_of_lt_left one_pos,e,he,L.lip,?_,fun _ hr => L.time hc hr,
    fun _ hh => L.shape hc hh,axial_splitting H h₁ le_rfl,axial_first H hk h₁ le_rfl⟩
  intro ρ hr h hh
  exact ⟨L.law _ hc _ hr _ hh,hb (show h ∈ Ioo 0 δ from ⟨hh.1,
    hh.2.trans_le (min_le_right ..)⟩) ρ hr⟩
end Corner.ShapeExpansion

-- Fibre-weighted version of Resonant.ShapeExpansion.Package
namespace Corner.ShapeExpansion
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (AxialReady)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : AxialBlock v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}
open ShapeOrbit (observe)
open ShapeRead (Estimate)
open ShapeTruncate (remainder)
variable {k J : ℕ}

lemma axial_waves (hr : ρ ∈ interior B.K) :
    Waves v (B.Y ρ) (B.levels ρ) (ShapeFrame.axial_waves B ρ) :=
  ShapeGraph.waves (axial_bounds B) (axial_expansion B) hr (B.beta (interior_subset hr))

lemma axial_shape (hk : K ⊆ interior B.K) :
    ShapeBounds v K B.Y B.levels (ShapeFrame.axial_waves B) :=
  fun _ hc hi => axial_bounds B _ hc (hi.trans hk)

lemma axial_trace (hi : ShapeInterval P.I K) (hk : K ⊆ interior B.K) :
    ShapeGraph.HighTrace K B.levels := by
  obtain ⟨_,_,_,_,h⟩ := ShapeCount.axial_levels hk (interval_compact hi)
  exact ShapePair.axial_high_trace h

theorem axial_centers (hi : ShapeInterval P.I K) (hk : K ⊆ interior B.K) :
    ShapeCenters v K B.levels :=
  ShapeGraph.axial_centers B.cal hi (fun _ hr => B.torus (interior_subset (hk hr)))
    (fun _ hr => B.beta (interior_subset (hk hr))) (axial_shape hk) (axial_trace hi hk)

theorem axial_separated (hi : ShapeInterval P.I K) (hk : K ⊆ interior B.K) :
    ∀ᵐ ρ ∂volume, ρ ∈ K → SeparateDegrees v (B.Y ρ) :=
  InverseSquare.axial_separate B.cal hi (fun _ hr =>
    ⟨B.torus (interior_subset (hk hr)),axial_waves (hk hr)⟩) (axial_centers hi hk)
end Corner.ShapeExpansion
