module
public import Resonant.FibreShape.Peel
public import Resonant.ShapeCount.Uniform
public import Resonant.ShapeCount.Ready
public import Resonant.ShapePair.Center
public import Resonant.ShapePair.Separation
public import Resonant.ShapePair.Trace
public import Resonant.PairResolvent.Shape
public import Resonant.OperatorJets.Open
public import Resonant.OperatorJets.Path

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ShapeCount.Uniform
namespace Corner.ShapeCount
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
open AngularTest (Sample)
open SmallEnergy (Close State)
variable {A E₀ : ℝ} {d : ℝ → ℂ}

lemma axial_upper (B : AxialBlock v P) (S : Scale) (γ C : ℝ) :
    ∃ A D : ℝ, 0 < D ∧ SmallBand.threshold (coefficient S γ C + 1) A ≤ D ∧
      ∀ ρ ∈ B.K, ρ⁻¹ ≤ A ∧ ρ⁻¹ ≤ D ∧ ρ ≤ D ∧ Rungs.constant (B.Y ρ) ≤ D := by
  obtain ⟨A,ha,hi⟩ := SmallBand.axial_uniform_inverse B
  obtain ⟨E₁,_,ht⟩ := ShapeSpeed.axial_compact_factor B
  obtain ⟨E₂,hu⟩ := B.compact.exists_bound_of_continuousOn continuousOn_id
  let D := max A (max (SmallBand.threshold (coefficient S γ C + 1) A) (max E₁ E₂))
  have hl : A ≤ D := le_max_left ..
  refine ⟨A,D,ha.trans_le hl,(le_max_left ..).trans (le_max_right ..),fun ρ hr =>
    ⟨hi _ hr,(hi _ hr).trans hl,?_,?_⟩⟩
  · exact (le_abs_self ρ).trans ((hu ρ hr).trans
      ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))))
  exact (ht _ hr).trans ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))

theorem axial_count (H : ShapeSpeed.AxialUniform B K S γ C C ε)
    (G : Rungs.Ground v S γ) (hc : 0 < C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ m : ℕ, ∃ p ≤ 2,
      CCount v (B.Y ρ) h m (Icc (-(h^3)) (h^3)) p := by
  obtain ⟨k,E₀,_,he⟩ := ShapePotential.axial_tested H.inside H.compact G.potential
  obtain ⟨A,D,hd,hc',hu⟩ := axial_upper B S γ C
  filter_upwards [he,exclude v S γ hc hd E₀ k,near G.pos H.interval.positive]
    with h hf hx hh ρ hr m
  have ht := H.point _ hr _ hh.1
  obtain ⟨hA,hi,hρ,hD⟩ := hu _ ht.inside
  rcases SmallBand.axial_alternative ht hh.2.1 hh.2.2 hA m with ok|⟨hb,ht'⟩
  · exact ok
  have hh' : SmallEnergy.Close v S (B.Y ρ) h m γ C D :=
    ⟨ht.toComparison,hh.2.2,hd,hi,hρ,hb.trans (mul_le_mul_of_nonneg_right hc' (sq_nonneg h))⟩
  exact (hx _ _ hh' (B.smooth (B.inside ht.inside)) hD (hf ρ hr).1 ht').elim
end Corner.ShapeCount

-- Fibre-weighted version of Resonant.ShapeCount.Ready
namespace Corner.ShapeCount
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
open AngularTest (Sample)
open SmallEnergy (Close State)
variable {A E₀ : ℝ} {d : ℝ → ℂ}

structure AxialReady (B : AxialBlock v P) (K : Set ℝ) (S : Scale) (γ C ε : ℝ) : Prop
    extends ShapeSpeed.AxialUniform B K S γ C C ε where
  ground : Rungs.Ground v S γ
  pos : 0 < C
  law : ∀ c ≤ γ/8, ∀ ρ ∈ K, ∀ h ∈ Ioo 0 ε,
    LevelLaw v (B.Y ρ) (B.levels ρ) c (ShapeSpeed.majorant v S γ C C) h

lemma AxialReady.shrink (H : AxialReady B K S γ C ε) (hd : 0 < δ) (he : δ ≤ ε) :
    AxialReady B K S γ C δ := by
  have hi : Ioo 0 δ ⊆ Ioo 0 ε := Ioo_subset_Ioo le_rfl he
  exact ⟨⟨H.compact,H.inside,⟨hd,fun ρ hr h hh => H.interval.regular ρ hr h (hi hh)⟩,
    fun ρ hr h hh => H.point ρ hr h (hi hh)⟩,H.ground,H.pos,
    fun c hc ρ hr h hh => H.law c hc ρ hr h (hi hh)⟩

theorem axial_ready (hk : K ⊆ interior B.K) (hc : IsCompact K) (G : Rungs.Ground v S γ) :
    ∃ C ε, AxialReady B K S γ C ε := by
  obtain ⟨C,hC,ε,H⟩ := ShapePotential.axial_uniform hk hc G
  obtain ⟨δ,hd,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (axial_count H G hC)
  let e := min ε δ
  have h₁ : Ioo 0 e ⊆ Ioo 0 ε := Ioo_subset_Ioo le_rfl (min_le_left ..)
  have h₂ : Ioo 0 e ⊆ Ioo 0 δ := Ioo_subset_Ioo le_rfl (min_le_right ..)
  refine ⟨C,e,⟨hc,hk,⟨lt_min H.interval.positive hd,fun ρ hr h hh =>
    H.interval.regular ρ hr h (h₁ hh)⟩,fun ρ hr h hh => H.point ρ hr h (h₁ hh)⟩,G,hC,?_⟩
  intro c h₀ ρ hr h hh
  exact ⟨(H.point _ hr _ (h₁ hh)).ordered,fun m _ => hb (h₂ hh) ρ hr m,
    fun _ _ => H.level h₀ hr (h₁ hh)⟩

theorem axial_levels (hk : K ⊆ interior B.K) (hc : IsCompact K) :
    ∃ S γ C ε, AxialReady B K S γ C ε := by
  obtain ⟨S,hs⟩ := Meridian.scale B.cal.lower
  obtain ⟨γ,hg⟩ := Rungs.ground B.cal hs
  exact ⟨S,γ,axial_ready hk hc hg⟩
end Corner.ShapeCount

-- Fibre-weighted version of Resonant.ShapePair.Center
namespace Corner.ShapePair
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
open Rungs ShapeSpeed
open Passage (ix)
variable {A E : ℝ} {Q : Problem S} {R : Resolution Q} {N : ℕ}

lemma axial_center_cell (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (hz : meanLevel (B.levels ρ) h n m = 0) :
    |cell v (B.Y ρ) h n m| ≤ γ/8 := by
  have W := H.window H.ordered (B.beta H.inside)
  have he (s : Bool) := capped W.rel W.tiny W.ground (right_mem_Icc.mpr zero_le_one)
    (W.read n m s)
  rw [meanLevel] at hz
  have hm : min γ (cell v (B.Y ρ) h n m) ≤ γ/8 := by
    linarith only [he false,he true,hz,W.narrow]
  have hu := (min_le_iff.mp hm).resolve_left (by linarith only [H.ground.pos])
  have ht (s : Bool) := Rungs.close W.rel W.tiny W.ground (right_mem_Icc.mpr zero_le_one)
    (W.read n m s) (hu.trans (by linarith only [H.ground.pos]))
  exact abs_le.mpr ⟨by linarith only [abs_le.mp (ht false),abs_le.mp (ht true),hz,W.narrow],hu⟩

lemma axial_cell_bound (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (hb : cell v (B.Y ρ) h n m ≤ γ/2) (s : Bool) :
    |B.levels ρ h n m s - cell v (B.Y ρ) h n m| ≤ coefficient S γ C * h^2 := by
  apply H.estimate (OpTime.ordered H.ground.potential H.valid (H.ordered n m s))
  unfold cell at hb
  linarith only [hb,sq_nonneg (h*m)]

lemma axial_cell_large (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (hb : γ/2 ≤ cell v (B.Y ρ) h n m) (s : Bool) :
    3*γ/8 ≤ B.levels ρ h n m s := by
  have W := H.window H.ordered (B.beta H.inside)
  have he := capped W.rel W.tiny W.ground (right_mem_Icc.mpr zero_le_one) (W.read n m s)
  have hl := le_min (half_le_self H.ground.pos.le) hb
  linarith only [hl,he,W.narrow]
end Corner.ShapePair

-- Fibre-weighted version of Resonant.ShapePair.Separation
namespace Corner.ShapePair
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
open Rungs ShapeSpeed
open Passage (ix)
variable {A E : ℝ} {Q : Problem S} {R : Resolution Q} {N : ℕ}

lemma axial_space (B : AxialBlock v P) (A : ℝ) (hg : 0 < γ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ B.K, ∀ n, High h n → Space ρ h γ A n := by
  obtain ⟨D,hD,hb⟩ := SmallBand.axial_uniform_inverse B
  have hu := tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1/3:ℝ) < 0)
  have ht : Tendsto (fun h : ℝ => 2*width A h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [width] using (((Azimuth.small.pow 2).const_mul (A+1)).const_mul 2)
  filter_upwards [hu.eventually (eventually_gt_atTop (D^2*|4*(A+1)|)),
    ht.eventually (gt_mem_nhds (by positivity : 0 < γ/8))] with h hn hs ρ hr n he
  have hp : 0 < ρ := (B.smooth (B.inside hr)).1
  refine ⟨?_,hs⟩
  rw [← div_lt_iff₀' (sq_pos_of_pos hp),div_eq_inv_mul,← inv_pow]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hb ρ hr) 2) (abs_nonneg _)))
    (lt_of_lt_of_le hn he)

lemma axial_spacing (hk : k < n) (hp : 0 < ρ) :
    ρ^2*n*h^2 ≤ cell v (B.Y ρ) h n m - cell v (B.Y ρ) h k m := by
  have hi := SmallBand.spacing hk hp
  rw [← sub_div,le_div_iff₀ hp] at hi
  change _ ≤ (-v.a + (h*ρ*n)^2 + (h*m)^2) - (-v.a + (h*ρ*k)^2 + (h*m)^2)
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg h)]

lemma axial_margin (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (hs : Space ρ h γ (coefficient S γ C) n)
    (hb : cell v (B.Y ρ) h n m ≤ γ/4) :
    Margin (B.levels ρ) h n m (cell v (B.Y ρ) h n m) (width (coefficient S γ C) h) := by
  have ha := H.coefficient_pos
  have hh := H.valid.hp
  have hp : 0 < ρ := H.valid.rho
  have hn : n ≠ 0 := by
    intro hn
    have ht := hs.large
    rw [hn,Nat.cast_zero,mul_zero] at ht
    linarith
  have h₀ : cell v (B.Y ρ) h n m ≤ γ/2 := hb.trans (by linarith [H.ground.pos])
  have hl := axial_spacing (B := B) (h := h) (m := m) (show n-1 < n by omega) hp
  have hr := axial_spacing (B := B) (h := h) (m := m) (Nat.lt_succ_self n) hp
  have ht := mul_lt_mul_of_pos_right hs.large (sq_pos_of_pos hh)
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ n)) (sq_nonneg ρ))
    (sq_nonneg h)
  have hl' : cell v (B.Y ρ) h (n-1) m ≤ γ/2 :=
    le_trans (sub_nonneg.mp (le_trans (by positivity) hl)) h₀
  refine ⟨hn,?_,?_,fun s => ?_⟩
  · unfold width
    linarith only [hl,ht,(abs_le.mp (axial_cell_bound H hl' true)).2,
      mul_pos ha (sq_pos_of_pos hh),sq_pos_of_pos hh]
  · rcases le_total (cell v (B.Y ρ) h (n+1) m) (γ/2) with he|he
    · unfold width
      linarith only [hr,ht,hu,(abs_le.mp (axial_cell_bound H he false)).1,
        mul_pos ha (sq_pos_of_pos hh),sq_pos_of_pos hh]
    linarith only [hb,hs.small,axial_cell_large H he false]
  unfold width
  linarith only [axial_cell_bound H h₀ s]
end Corner.ShapePair

-- Fibre-weighted version of Resonant.ShapePair.Trace
namespace Corner.ShapePair
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
open Rungs ShapeSpeed
open Passage (ix)
variable {A E : ℝ} {Q : Problem S} {R : Resolution Q} {N : ℕ}

lemma Rim.axial_witness (H : Rim (B.levels ρ) h n m a r) (hn : n ≠ 0)
    (hs : S.L.potential = v.lower) (hd : Valid (B.Y ρ) h) :
    PairContour.Witness (B.op S m (ρ,h)) a r (meanLevel (B.levels ρ) h n m) := by
  let b := hd.bound S
  obtain ⟨R⟩ := resolve (b.problem m)
  have he : Marks R (B.levels ρ) h m :=
    marks hs b R (fun k => (B.exact_levels hd).ordered k m)
  exact ⟨_,R,_,_,rfl,H.off hn he,diff hn,H.is_pair hn he,by rw [meanLevel,he,he]⟩

lemma Rim.axial_eventually (J : B.Interval ε) (hq : q ∈ B.box ε)
    (H : Rim (B.levels q.1) q.2 n m a r) :
    ∀ᶠ p in 𝓝 q, Rim (B.levels p.1) p.2 n m a r := by
  have hc (k : ℕ) (s : Bool) : ContinuousAt (fun p : Plane => B.levels p.1 p.2 k m s) q :=
    (J.lip k m s).continuousOn.continuousAt ((B.isOpen_box ε).mem_nhds hq)
  have hb (s : Bool) : ∀ᶠ p in 𝓝 q, |B.levels p.1 p.2 n m s - a| < r :=
    ((hc n s).sub continuousAt_const).abs.eventually (gt_mem_nhds (H.both s))
  filter_upwards [(hc (n-1) true).eventually (gt_mem_nhds H.prev),
    (hc (n+1) false).eventually (lt_mem_nhds H.next),hb false,hb true] with p ht hu hf hg
  exact ⟨ht,hu,by rintro (_|_) <;> assumption⟩

theorem Rim.axial_smooth (J : B.Interval ε) (hq : q ∈ B.box ε)
    (hs : S.L.potential = v.lower) (hr : 0 < r)
    (hn : n ≠ 0) (H : Rim (B.levels q.1) q.2 n m a r) :
    ContDiffAt ℝ ∞ (Function.uncurry (ShapeGraph.mean B.levels n m)) q := by
  apply PairContour.meanAt (a := a) ((J.at_point hq).smooth S m) hr
  filter_upwards [H.axial_eventually J hq,(B.isOpen_box ε).eventually_mem hq] with p hp hp'
  exact hp.axial_witness hn hs (J.regular _ hp'.1 _ hp'.2).toValid

theorem axial_high_trace (H : ShapeCount.AxialReady B K S γ C ε) : ShapeGraph.HighTrace K B.levels := by
  filter_upwards [axial_space B (coefficient S γ C) H.ground.pos,Ioo_mem_nhdsGT H.interval.positive]
    with h hs hh ρ hr n m hn hz
  have F := H.point _ hr _ hh
  have G := axial_margin F (hs ρ F.inside n hn)
    ((abs_le.mp (axial_center_cell F hz)).2.trans (by linarith only [H.ground.pos]))
  have hw := width_pos F.coefficient_pos hh.1
  exact Rim.axial_smooth H.interval ⟨H.inside hr,hh⟩ H.ground.potential hw G.pos (G.rim hh.1 hw)
end Corner.ShapePair

-- Fibre-weighted version of Resonant.PairResolvent.Shape
namespace Corner.PairResolvent
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
open Rungs ShapeSpeed
open Passage (ix)
variable {A E : ℝ} {Q : Problem S} {R : Resolution Q} {N : ℕ}
open PairContour (form)
open ShapePair
variable {ξ : ℂ}

lemma axial_safe (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (hs : Space ρ h γ (coefficient S γ C) n) (hc : center v ρ h n m ≤ γ/4) (θ : ℝ) :
    Safe (B.op S m (ρ,h)) ρ h (onCircle v ρ h (coefficient S γ C) n m θ) := by
  let b := H.valid.bound S
  obtain ⟨R⟩ := resolve (b.problem m)
  have he : Marks R (B.levels ρ) h m := marks H.ground.potential b R (fun k => H.ordered k m)
  have hh := H.valid.hp
  have hr : 0 < ρ := H.valid.rho
  have hw := width_pos H.coefficient_pos hh
  have hb : h^2 ≤ width (coefficient S γ C) h := by
    unfold width
    linarith only [mul_pos H.coefficient_pos (sq_pos_of_pos hh)]
  have hg : Gap R (onCircle v ρ h (coefficient S γ C) n m θ) (h^2) :=
    fun k => (ShapePair.axial_margin H hs hc).distance he hb k (Variation.point_norm hw θ)
  exact ⟨hg.inv (sq_pos_of_pos hh),hg.bound (sq_pos_of_pos hh) (floor H.toComparison m)
    (coercive_pos hr hh)⟩
end Corner.PairResolvent

-- Fibre-weighted version of Resonant.OperatorJets.Open
namespace Corner.OperatorJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {R : Regime ι} {a : ι → X} {F : ι → X → Y} {n k : ℕ} {b : Bool}
  {f g d : ι → X → ℝ} {ξ : ι → X → ℂ} {S : Scale} {T : ι → X → Op S}
open Orbit Strip ContourJets
open scoped BoundedContinuousFunction
variable {q : Strip.Plane} {p : ι → Strip.Plane} {U : ι → X → Strip.Plane → ℝ}
  {I : Set ℝ} {A ρ h r : ℝ} {t : Param} {i j : Axis} {m : ℕ}
  {v : Normal} {P : Revolution} {B : ShapeStrip.AxialBlock v P}
variable {D : ι → X → Strip.Plane} {W : ι → X → Param} {w : X → Param} {l : X → Strip.Plane}
  {M : ι → ℕ} {G : ι → X → (Strip.Plane → ℝ)}
variable [FiniteDimensional ℝ X]

def axial_shifted (B : ShapeStrip.AxialBlock v P) (S : Scale) (i j : Axis)
    (l : X → Strip.Plane) (w : X → Param) (x : X) (p : Strip.Plane) :=
  Strip.correction S (B.Y (l x).1) (l x).2 i j ((w x).1+p)
omit [FiniteDimensional ℝ X] in

lemma axial_local_field (hd : B.OpenAt (l x).1 (l x).2)
    (hl : ContourJets.Regular l x) (hw : ContourJets.Regular w x) (S : Scale) (i j : Axis) :
    Local (axial_shifted B S i j l w) x :=
  local_translate (G := fun q => Strip.correction S (B.Y q.1) q.2 i j) (e := fun x => (w x).1)
    ⟨_,hd.local_field S i j⟩ hl (hw.mono fun _ hi => hi.fst)

lemma axial_patch (hd : B.OpenAt (l x).1 (l x).2) (hl : ContourJets.Regular l x)
    (hw : ContourJets.Regular w x) (S : Scale) :
    ContDiffAt ℝ ∞ (fun y => rotatePatch S (B.Y (l y).1) (l y).2 (w y)) x := by
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact composeAt (((smooth_adjoint S).comp (smooth_slot S i)).contDiffAt.comp x hw.self_of_nhds)
    (composeAt (smooth (axial_local_field hd hl hw S i j))
      ((smooth_slot S j).contDiffAt.comp x hw.self_of_nhds))

def axial_moved (B : ShapeStrip.AxialBlock v P) (S : Scale) (m : ℕ) (l : X → Strip.Plane)
    (w : X → Param) (x : X) := PairOrbit.rotate S (B.Y (l x).1) (l x).2 m (w x)

lemma axial_movedAt (hd : B.OpenAt (l x).1 (l x).2)
    (hl : ContourJets.Regular l x) (hw : ContourJets.Regular w x) (S : Scale) (m : ℕ) :
    ContDiffAt ℝ ∞ (axial_moved B S m l w) x := by
  have ht := hl.self_of_nhds
  have hu := hw.self_of_nhds
  have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp x ((ht.snd.mul ht.fst).pow 2)
  have hm := Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((ht.snd.mul (contDiffAt_const (c := (m:ℝ)))).pow 2)
  have hz := ((smooth_square S).comp (smooth_axial S)).contDiffAt.comp x hu
  have he := PairContour.smulAt hc (Strip.square (Meridian.X S.A))
  have hb := (smooth_mass S).contDiffAt.comp x hu
  exact (((hz.add he).add hb).add (axial_patch hd hl hw S)).add
    (PairContour.smulAt hm (Meridian.base S))

lemma axial_moved_regular (hd : B.OpenAt (l x).1 (l x).2)
    (hl : ContourJets.Regular l x) (hw : ContourJets.Regular w x) (S : Scale) (m : ℕ) :
    ContourJets.Regular (axial_moved B S m l w) x := by
  filter_upwards [hl.self_of_nhds.continuousAt.eventually (eventually_eventually_nhds.mpr hd),
    eventually_eventually_nhds.mpr hl,eventually_eventually_nhds.mpr hw] with y hy hl hw
  exact axial_movedAt hy hl hw S m
end Corner.OperatorJets

-- Fibre-weighted version of Resonant.OperatorJets.Path
namespace Corner.OperatorJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {R : Regime ι} {a : ι → X} {F : ι → X → Y} {n k : ℕ} {b : Bool}
  {f g d : ι → X → ℝ} {ξ : ι → X → ℂ} {S : Scale} {T : ι → X → Op S}
open Orbit Strip ContourJets
open scoped BoundedContinuousFunction
variable {q : Strip.Plane} {p : ι → Strip.Plane} {U : ι → X → Strip.Plane → ℝ}
  {I : Set ℝ} {A ρ h r : ℝ} {t : Param} {i j : Axis} {m : ℕ}
  {v : Normal} {P : Revolution} {B : ShapeStrip.AxialBlock v P}
variable {D : ι → X → Strip.Plane} {W : ι → X → Param} {w : X → Param} {l : X → Strip.Plane}
  {M : ι → ℕ} {G : ι → X → (Strip.Plane → ℝ)}
variable [FiniteDimensional ℝ X]

structure AxialDataAt (B : ShapeStrip.AxialBlock v P) (R : Regime ι) (a : ι → X)
    (D : ι → X → Strip.Plane) (W : ι → X → Param) : Prop where
  reg : ∀ᶠ k in R.l, B.OpenAt (D k (a k)).1 (D k (a k)).2 ∧
    ContourJets.Regular (D k) (a k) ∧ ContourJets.Regular (W k) (a k)
  zero : ∀ᶠ k in R.l, W k (a k) = 0
  scale : ∀ n, Path R a false n D
  shift : ∀ n, Path R a false n W

def AxialFields (B : ShapeStrip.AxialBlock v P) (S : Scale) (R : Regime ι) (a : ι → X)
    (D : ι → X → Strip.Plane) (W : ι → X → Param) :=
  ∀ i j (p : ι → Strip.Plane) n, Path R a false n
    (fun k x => axial_shifted B S i j (D k) (W k) x (p k))

lemma axial_patch_path (H : AxialDataAt B R a D W) (hf : AxialFields B S R a D W) (n : ℕ) :
    Path R a false n (fun k x => rotatePatch S (B.Y (D k x).1) (D k x).2 (W k x)) := by
  apply sum
  intro i _
  apply sum
  intro j _
  have hl := H.reg.mono fun _ h => axial_local_field h.1 h.2.1 h.2.2 S i j
  exact entry S i j (H.shift n) H.zero (mult_path hl (fun p => hf i j p n))

theorem axial_moved_path (H : AxialDataAt B R a D W) (hf : AxialFields B S R a D W)
    (hm : Cost R false (fun i => (M i:ℝ))) (n : ℕ) :
    Path R a false n (fun k => axial_moved B S (M k) (D k) (W k)) := by
  have hρ := (H.scale n).clm (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hh := (H.scale n).clm (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hc := ((hh.mul hρ).pow 2).clm Complex.ofRealCLM
  have ht := ((hh.mul (Run.fixed hm)).pow 2).clm Complex.ofRealCLM
  have hz := fixed ((smooth_square S).comp (smooth_axial S)) (H.shift n) H.zero
  have he := cmul hc (Run.const R a n (Strip.square (Meridian.X S.A)))
  have hb := fixed (smooth_mass S) (H.shift n) H.zero
  exact (((hz.add he).add hb).add (axial_patch_path H hf n)).add
    (cmul ht (Run.const R a n (Meridian.base S)))
end Corner.OperatorJets
