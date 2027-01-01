module
public import Resonant.FibreShape.Select
public import Resonant.ShapeRemainder.Partial
public import Resonant.ShapeRemainder.Control
public import Resonant.ShapeRemainder.Actual
public import Resonant.ShapeRemainder.Difference
public import Resonant.ShapeRemainder.Slices
public import Resonant.ShapeRemainder.Upgrade
public import Resonant.ShapeTruncate.Uniform
public import Resonant.ShapeTruncate.Short
public import Resonant.ShapeTruncate.Match

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ShapeRemainder.Partial
namespace Corner.ShapeRemainder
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
open ShapeOrbit (tilt moving observe poly)

lemma axial_base_in (H : AxialReady B K S γ C ε) (J : Zone v K γ d R N M) :
    ∀ᶠ i in R.l, base (d i) (R.h i) (N i) ∈ region K v γ := by
  filter_upwards [J.shape,J.axial_k_pos H,J.k_le,J.axial_pos H,J.nonzero,
    (J.axial_step_zero H).eventually (ge_mem_nhds one_pos)] with i hr hp hk hv hn ht
  exact ⟨⟨hr,hp.le,hk⟩,(step_pos hv hn).le,ht⟩

lemma axial_member (J : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : AxialReady B K S γ C ε) (hw : JetPull.Near R (fun _ => 0) w) :
    ∀ᶠ i in R.l, (base (d i) (R.h i) (N i),w i) ∈ box K v γ := by
  filter_upwards [axial_base_in H (J.zone (hi.trans interior_subset) H.ground.pos),
    (zero_of_near hw).eventually (closedBall_mem_nhds _ one_pos),
    (J.shifted hk hi H.ground.pos (zero_of_near hw)).shape] with i ha hb hc
  exact ⟨⟨ha,hb⟩,hc⟩
end Corner.ShapeRemainder

-- Fibre-weighted version of Resonant.ShapeRemainder.Control
namespace Corner.ShapeRemainder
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
open ShapeOrbit (moving observe)

lemma axial_partial_control (J : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : AxialReady B K S γ C ε) (ha : ∀ i, ShapeAmp.Amp (interior B.K) (U i)) :
    Controlled (orders R) (fun _ => (0:Hub)) (fun i => observe (approx U d R N i)) := by
  intro w hw n
  let p := fun i : ℕ × ι => base (d i.2) (R.h i.2) (N i.2)
  have he : ∀ᶠ i in (orders R).l, (p i,w i) ∈ box K v γ :=
    axial_member (core_up J) hk hi H hw
  have hc : Cost (orders R) false p :=
    in_compact (region_compact H.compact) (he.mono fun _ h => h.1.1)
  let f := fun j => moving U (ShapeSelect.length j)
  have hf : ∀ j r, r ∈ box K v γ → ContDiffAt ℝ ∞ (f j) r :=
    fun j r hr => ShapeOrbit.moving_at ha isOpen_interior _ r ⟨H.inside hr.2,trivial⟩
  have ht := family_path (σ := p) (a₀ := w) (box_compact H.compact) hf he hc
    (hw.control (Cost.const (orders R) (0:Hub))) n
  have h : (fun (i : ℕ × ι) y => f i.1 (p i,y)) = fun i => observe (approx U d R N i) := rfl
  rw [h] at ht
  exact ht
end Corner.ShapeRemainder

-- Fibre-weighted version of Resonant.ShapeRemainder.Actual
namespace Corner.ShapeRemainder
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

def axial_actual (B : AxialBlock v P) (d : ι → ℝ) (R : Regime ι) (N M : ι → ℕ)
    (i : ι) (y : Plane) :=
  demodulate (N i) (ShapeFrame.axial_waves B (d i*Real.exp y.2) (R.h i*Real.exp y.1) (N i) (M i))

lemma axial_actual_rapid (B : AxialBlock v P) (d : ι → ℝ) (R : Regime ι) (N M : ι → ℕ)
    (i : ι) (y : Plane) : rapidWave (axial_actual B d R N M i y) :=
  WaveBounds.demod_rapid (ShapeFrame.chosen_rapid ..) _

lemma axial_actual_path (hn : Cost R false (fun i => (N i:ℝ)))
    (hu : Mixed.Path R w b₀ n (axial_flight B d R N M)) (ha : Cost R false w) :
    Mixed.Path R w b₀ n (fun i => observe (axial_actual B d R N M i)) := by
  have hw := (JetPull.identity ha n).clm (ContinuousLinearMap.snd ℝ Plane Orbit.Param)
  have hx := (hw.clm (ContinuousLinearMap.fst ℝ Plane ℝ)).clm (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine (ContourJets.cmul (phase_path ((Run.fixed (frequency_cost hn true)).mul hx))
    (ShapeZone.isometry (fun i => modulate (N i) true) hu)).congr ?_
  filter_upwards with i
  filter_upwards with y
  rw [observe,axial_actual,← tint_true]
  exact modulate_act (ShapeFrame.chosen_rapid ..) .. 

theorem axial_actual_control (J : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : AxialReady B K S γ C ε) :
    Controlled R (fun _ => (0:Hub)) (fun i => observe (axial_actual B d R N M i)) := by
  intro w hw n
  have hu := J.axial_control hk hi H (ShapeSelect.axial_leading H) w hw n
  exact axial_actual_path ((J.zone (hi.trans interior_subset) H.ground.pos).axial_cost_n H)
    hu (hw.control (Cost.const R 0))

def axial_error (B : AxialBlock v P) (U : ShapeAmp.Terms) (d : ι → ℝ) (R : Regime ι)
    (N M : ι → ℕ) (i : ℕ × ι) (y : Plane) :=
  axial_actual B d R N M i.2 y - approx U d R N i y
end Corner.ShapeRemainder

-- Fibre-weighted version of Resonant.ShapeRemainder.Difference
namespace Corner.ShapeRemainder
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

lemma axial_local_rapid (J : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : AxialReady B K S γ C ε) (ha : ∀ i, ShapeAmp.Amp (interior B.K) (U i))
    (hw : JetPull.Near (orders R) (fun _ => 0) w₀) :
    ∀ᶠ i in (orders R).l, ∀ᶠ y in 𝓝 (w₀ i), rapidWave (approx U d R N i y.1) := by
  have he := (core_up J).shifted hk hi H.ground.pos (zero_of_near hw)
  filter_upwards [he.axial_inside H] with i hi
  have hh : Continuous (fun y : Hub => d i.2 * Real.exp y.1.2) := by fun_prop
  filter_upwards [hh.continuousAt.eventually (isOpen_interior.mem_nhds
    (show d i.2 * Real.exp (w₀ i).1.2 ∈ interior B.K from hi))] with y hy
  exact approx_rapid ha hy

theorem axial_controlled (J : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : AxialReady B K S γ C ε) (ha : ∀ i, ShapeAmp.Amp (interior B.K) (U i)) :
    Controlled (orders R) (fun _ => (0:Hub)) (fun i => observe (axial_error B U d R N M i)) := by
  intro w hw n
  have hu := axial_actual_control (core_up J) hk hi H w hw n
  have hv := axial_partial_control J hk hi H ha w hw n
  apply (hu.sub hv).congr
  filter_upwards [axial_local_rapid J hk hi H ha hw] with i hi
  filter_upwards [hi] with y hy
  exact observe_sub (V := axial_actual B d R N M i.2) (W := approx U d R N i)
    (axial_actual_rapid ..) hy
end Corner.ShapeRemainder

-- Fibre-weighted version of Resonant.ShapeRemainder.Slices
namespace Corner.ShapeRemainder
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

lemma axial_moved_both {τ d' : ℕ × ι → ℝ} (ht : Tendsto τ (orders R).l (𝓝 0))
    (J : Zone v K γ d' (Isolate.move ht) (up N) (up M)) (H : AxialReady B K S γ C ε)
    (hZ : ShapePeel.AxialExpansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E) :
    ∀ᶠ i in (orders R).l,
      waveNorm (ShapeTrial.approx U (ShapeSelect.length i.1) (d' i) ((Isolate.move ht).h i) (N i.2)
        - ShapeFrame.axial_waves B (d' i) ((Isolate.move ht).h i) (N i.2) (M i.2)) ≤
      127*((Isolate.move ht).h i)^i.1 := by
  apply eventually_orders.mpr
  filter_upwards [moved_down ht,eventually_gt_atTop 0,(eventually_orders (R := R)).mp J.shape,
    (eventually_orders (R := R)).mp J.bound,(eventually_orders (R := R)).mp J.high]
    with j hj hp h₁ h₂ h₃
  let T : Regime ι := ⟨R.l,fun i => timeH (R.h i) (τ (j,i)),hj⟩
  have he : Zone v K γ (fun i => d' (j,i)) T N M := ⟨h₁,h₂,h₃⟩
  exact (ShapeSelect.axial_both H he hZ ha hp).mono fun _ hi => hi.2
end Corner.ShapeRemainder

-- Fibre-weighted version of Resonant.ShapeRemainder.Upgrade
namespace Corner.ShapeRemainder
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

lemma axial_distance {i : ℕ × ι} {y : Plane} (hr : rapidWave (approx U d R N i y)) :
    waveNorm (axial_error B U d R N M i y) =
    waveNorm (ShapeTrial.approx U (ShapeSelect.length i.1)
      (d i.2*Real.exp y.2) (R.h i.2*Real.exp y.1) (N i.2) -
      ShapeFrame.axial_waves B (d i.2*Real.exp y.2) (R.h i.2*Real.exp y.1) (N i.2) (M i.2)) := by
  rw [axial_error,WaveGram.symm (axial_actual_rapid ..) hr,axial_actual,approx_at,ShapeTrial.approx,
    ← WaveBounds.same_norm (N i.2) (ShapeFrame.spin _ _ - _),WaveBounds.demod_sub,
    ShapeFrame.demod_spin]

theorem axial_negligible (J : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : AxialReady B K S γ C ε) (hZ : ShapePeel.AxialExpansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E) :
    Negligible (orders R) (fun _ => (0:Hub)) (fun i => observe (axial_error B U d R N M i)) := by
  intro w hw
  have ht := time_zero (zero_of_near hw)
  have he := (core_up J).shifted hk hi H.ground.pos (zero_of_near hw)
  have hb := axial_moved_both ht he H hZ ha
  apply Cost.of_le (((moved_powers ht).mul_left (Cost.const _ (127:ℝ))).mul
    (Cost.const _ (Real.sqrt period)))
  filter_upwards [hb,axial_local_rapid J hk hi H ha.amp hw] with i hp hr
  have hf : rapidWave (axial_error B U d R N M i (w i).1) :=
    sub_rapid (axial_actual_rapid ..) hr.self_of_nhds
  rw [observe,LinearIsometry.norm_map]
  apply le_trans _ (Real.le_norm_self _)
  rw [← div_le_iff₀ (Real.sqrt_pos.mpr Meridian.positive),← (read (Meridian.mem hf)).normalized,
    axial_distance hr.self_of_nhds]
  exact hp

theorem axial_small (J : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : AxialReady B K S γ C ε) (hZ : ShapePeel.AxialExpansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E) (n : ℕ) :
    Mixed.Path (orders R) (fun _ => (0:Hub)) true n
      (fun i => observe (axial_error B U d R N M i)) :=
  JetPull.upgrade (axial_controlled J hk hi H ha.amp) (axial_negligible J hk hi H hZ ha) n
end Corner.ShapeRemainder

-- Fibre-weighted version of Resonant.ShapeTruncate.Uniform
namespace Corner.ShapeTruncate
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
open ShapeRemainder (Params base region)
open ShapeOrbit (tilt poly delay)
open ShapeTransport (coeff)
variable {k o J : ℕ} {p : Params} {y : Plane}

theorem axial_uniform (H : AxialReady B K S γ C ε) (ha : ∀ i, ShapeAmp.Amp (interior B.K) (U i))
    (i j k l J m : ℕ) :
    ∃ b > 0, ∀ p ∈ region K v γ, Estimate (tail U J m p) i j k l b := by
  have hc := ShapeRemainder.region_compact (v := v) (γ := γ) H.compact
  exact ShapeRead.compact (D := tail U J m) hc
    (fun _ hp => tail_at ha isOpen_interior ⟨H.inside hp.1.1,trivial⟩ _ _)
    (fun _ hp => tail_rapid ha isOpen_interior ⟨H.inside hp.1.1,trivial⟩ _ _) i j k l

lemma axial_long (Z₀ : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : AxialReady B K S γ C ε) (hZ : ShapePeel.AxialExpansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E)
    (i j k l m : ℕ) :
    ∀ᶠ o in (atTop : Filter ℕ), ∀ᶠ a in R.l,
      Estimate (ShapeRemainder.axial_error B U d R N M (o,a)) i j k l ((R.h a)^m) := by
  refine (eventually_orders (R := R) (P := fun r => Estimate
    (ShapeRemainder.axial_error B U d R N M r) i j k l ((R.h r.2)^m))).mp ?_
  apply ShapeRead.small (ShapeRemainder.axial_small Z₀ hk hi H hZ ha) _ i j k l m
  have ht := ShapeRemainder.axial_local_rapid Z₀ hk hi H ha.amp
    (JetPull.Near.self (orders R) (fun _ => (0:Hub)))
  filter_upwards [ht] with r hr
  filter_upwards [hr] with y hy
  exact sub_rapid (ShapeRemainder.axial_actual_rapid ..) hy
end Corner.ShapeTruncate

-- Fibre-weighted version of Resonant.ShapeTruncate.Short
namespace Corner.ShapeTruncate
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
open ShapeRemainder (Params base region)
open ShapeOrbit (tilt poly delay)
open ShapeTransport (coeff)
variable {k o J : ℕ} {p : Params} {y : Plane}

def axial_difference (B : AxialBlock v P) (U : ShapeAmp.Terms) (J : ℕ)
    (ρ h : ℝ) (n m : ℕ) (y : Plane) : Wave :=
  demodulate n (ShapeFrame.axial_waves B (ρ*Real.exp y.2) (h*Real.exp y.1) n m) -
    poly U J (ρ,momentum ρ h n) (step ρ n) y

lemma axial_decompose (B : AxialBlock v P) (U : ShapeAmp.Terms) (d : ι → ℝ) (R : Regime ι)
    (N M : ι → ℕ) {o : ℕ} (he : ShapeSelect.length o = J+m) (a : ι) :
    axial_difference B U J (d a) (R.h a) (N a) (M a) =
    ShapeRemainder.axial_error B U d R N M (o,a) +
      (step (d a) (N a):ℂ)^J • tail U J m (base (d a) (R.h a) (N a)) := by
  let p := base (d a) (R.h a) (N a)
  change ShapeRemainder.axial_actual B d R N M a - poly U J p.1 p.2 =
    (ShapeRemainder.axial_actual B d R N M a - poly U (ShapeSelect.length o) p.1 p.2) +
      (p.2:ℂ)^J • tail U J m p
  rw [he,poly_split]
  abel

theorem axial_short (Z₀ : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : AxialReady B K S γ C ε) (hZ : ShapePeel.AxialExpansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E)
    (i j k l J : ℕ) :
    ∃ b > 0, ∀ᶠ a in R.l, Estimate (axial_difference B U J (d a) (R.h a) (N a) (M a))
      i j k l (b*(step (d a) (N a))^J) := by
  obtain ⟨o,ho,ho'⟩ := ((axial_long Z₀ hk hi H hZ ha i j k l J).and
    (eventually_ge_atTop J)).exists
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show J ≤ ShapeSelect.length o by
    unfold ShapeSelect.length; omega)
  obtain ⟨b,hb,ht⟩ := axial_uniform H ha.amp i j k l J m
  have hz := Z₀.zone (hi.trans interior_subset) H.ground.pos
  refine ⟨(ceiling v γ)^J+b,add_pos_of_nonneg_of_pos
    (pow_nonneg (Real.sqrt_nonneg _) _) hb,?_⟩
  filter_upwards [ho,R.pos,hz.axial_k_pos H,hz.k_le,ShapeRemainder.axial_base_in H hz]
    with a hr hh hp hu ha
  rw [axial_decompose B U d R N M hm]
  exact (hr.add ((ht _ ha).smul _)).mono (bound hh hp hu b J)
end Corner.ShapeTruncate

-- Fibre-weighted version of Resonant.ShapeTruncate.Match
namespace Corner.ShapeTruncate
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (Ready)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : AxialBlock v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}
open ShapeOrbit (observe)
open ShapeRead (Estimate)
open ShapeRemainder (Params base region)
open ShapeOrbit (tilt poly delay)
open ShapeTransport (coeff)
variable {k o J : ℕ} {p : Params} {y : Plane}

def axial_remainder (B : AxialBlock v P) (U : ShapeAmp.Terms) (J : ℕ) (ρ h : ℝ) (n m : ℕ)
    (y : Plane) : Wave :=
  let r := ρ*Real.exp y.2
  let H := h*Real.exp y.1
  let t := meridianK (B.Y r) H n
  demodulate n (ShapeFrame.axial_waves B r H n m) - LeadingWave v 0 -
    ∑ l ∈ Finset.range J, H^(l+1) • coeff U (l+1) r t

lemma axial_match_remainder (B : AxialBlock v P) (ha : U 0 = fun _ => Ripple.ground v)
    (hh : 0 < h) (ρ : ℝ) (n m J : ℕ) :
    axial_difference B U (J+1) ρ h n m = axial_remainder B U J ρ h n m := by
  funext y
  rw [axial_difference,ShapeOrbit.poly_eq,sum ha (mul_pos hh (Real.exp_pos _)),← sub_sub]
  rfl

lemma axial_constant (B : AxialBlock v P) (U : ShapeAmp.Terms) (ρ h : ℝ) (n m : ℕ) :
    axial_remainder B U 0 ρ h n m = fun y : Plane =>
      demodulate n (ShapeFrame.axial_waves B (ρ*Real.exp y.2) (h*Real.exp y.1) n m) -
        Ripple.ground v := by
  funext y
  simp [axial_remainder,lead]
end Corner.ShapeTruncate
