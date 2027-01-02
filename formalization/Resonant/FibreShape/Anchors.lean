module
public import Resonant.FibreShape.Form
public import Resonant.SpinForm.Patch
public import Resonant.SpinForm.Stable
public import Resonant.SpinSource.Multiplier
public import Resonant.SpinSource.Waves
public import Resonant.SpinSource.Close

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.SpinForm.Patch
namespace Corner.SpinForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian Strip
open ModeCut (normE normE_sq)
open ModeProduct (solve moment)
open PoleSource (Pair Sources)
open PoleForm (Coercive cost cost_pos Difference)
open PoleInverse (Solution)
open Quartic (Gap Allowed)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {S : Scale} {u w : graph S.A} {f g : Wave} {Q : Op S}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
open SlowSource (rhs partner)
open PoleGap (degree)
open SpinCenter (Values)
variable {ξ ζ : Wave}
open SpinMoment (lag Stable)
open ShapeStrip (AxialBlock)
open Rayleigh (energy)
open PoleSource (Control)
open SpinCenter (band)
variable {P : Revolution} {G : AxialBlock v P} {x y z s : ℝ}

lemma axial_patch (hs : S.L.potential = v.lower) (hx : x ∈ interior G.K) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Patch S (G.Y x) h := by
  have hk : {x} ⊆ interior G.K := singleton_subset_iff.mpr hx
  obtain ⟨k,A,_,ha⟩ := ShapePotential.axial_tested hk isCompact_singleton hs
  obtain ⟨B,_,hb⟩ := ShapeSpeed.axial_compact_factor G
  filter_upwards [ha,G.open_at,self_mem_nhdsWithin,
    (GroundForm.tiny A B k).eventually (ge_mem_nhds (by norm_num : 0 < (1:ℝ)/2))] with h he ho hh ht u
  have hi := interior_subset hx
  have hm := G.smooth (G.inside hi)
  have hl := hb x hi
  have hu := ho x hx
  have hf := mul_le_mul_of_nonneg_right ht (Rungs.weight_nn (G.Y x) h u)
  have hh' : 0 ≤ h := le_of_lt hh
  specialize he x (mem_singleton x)
  refine ⟨(PoleForm.tested_energy hm hh' hl he.1 u).trans hf,?_,?_,?_⟩
  · exact energy (ShapeSpeed.axial_variation G S true (x,h)) u
  · exact ShapeSpeed.axial_patch_deriv (q := (x,h)) hu u true
  rw [Real.norm_eq_abs]
  exact (PoleForm.tested_energy hm hh' hl (he.2 true) u).trans hf
end Corner.SpinForm

-- Fibre-weighted version of Resonant.SpinForm.Stable
namespace Corner.SpinForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian Strip
open ModeCut (normE normE_sq)
open ModeProduct (solve moment)
open PoleSource (Pair Sources)
open PoleForm (Coercive cost cost_pos Difference)
open PoleInverse (Solution)
open Quartic (Gap Allowed)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {S : Scale} {u w : graph S.A} {f g : Wave} {Q : Op S}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
open SlowSource (rhs partner)
open PoleGap (degree)
open SpinCenter (Values)
variable {ξ ζ : Wave}
open SpinMoment (lag Stable)
open ShapeStrip (AxialBlock)
open Rayleigh (energy)
open PoleSource (Control)
open SpinCenter (band)
variable {P : Revolution} {G : AxialBlock v P} {x y z s : ℝ}

lemma axial_stable (hs : S.L.potential = v.lower) (hx : x ∈ interior G.K) (hv : Calibrated v)
    (ht : (G.Y x).toroidal = true) (hw : Waves v (G.Y x) L ψ)
    (hd : SeparateDegrees v (G.Y x)) (H : Hit R L N D) (E : Anchor R L N D W) (ha : 0 < A) :
    ∀ᶠ i in R.l, SpinMoment.Stable S v (G.Y x) (D i) (R.h i) (W i) (lag (R.h i) (W i))
      A (price (4*(1+v.a))) := by
  have hm := G.smooth (G.inside (interior_subset hx))
  filter_upwards [H.active,H.selected hv hm ht hw hd (le_refl 10),E.center,E.local_mem,
    E.down.eventually (CenterRank.selected hv hm hw (fun _ => hd)),SpinCenter.across (R := R) (axial_patch hs hx),
    SpinCenter.reach ht hw H one_pos,R.down.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4))]
    with i hi he hc hu hc' hp hk hh
  have hl := CenterBlocks.allowed he hi.1
  have hr := CenterBlocks.allowed (hc' (N i) (D i) ⟨.inl ht,hc.1,hc.2.2⟩) hi.1
  have hm' := SpinCenter.inside (R.h i)
  have ht' := SpinCenter.small (show R.h i ∈ Ioo (0:ℝ) (1/2) from ⟨hh.1,by linarith [hh.2]⟩) hu
  refine ⟨hs,⟨by linarith [hh.2],by linarith [hh.2,ht'.2],(ratios hh hu).1⟩,
    ⟨ha,by unfold price; linarith [hv.a_pos]⟩,hl,hr,(hp _ hm').coercive,(hp _ hu).coercive,?_⟩
  exact fun τ => form hl.valid hr.valid hh hu hp (limit hv (hk _ hm') τ)
end Corner.SpinForm

-- Fibre-weighted version of Resonant.SpinSource.Multiplier
namespace Corner.SpinSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
open Strip (Plane)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor across inside band)
open SpinMoment (lag)
open ShapeStrip (AxialBlock)
open SlowSource (rhs partner)
open PoleSource (Pair Sources axial_formula axial_at_zero profile_bound gate_bound gate_off envelope controlled
  restore unit_of_frame)
open ShapeFrame (waves)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
  {P : Revolution} {G : AxialBlock v P} {x y z s : ℝ} {f g u w : Wave}

lemma axial_coefficient (hx : x ∈ interior G.K) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ ({x} : Set ℝ), ∀ z w, PoleSource.Control (PoleSource.axial_coeff G z w) (ρ,h) C := by
  have hd : ShapeSlide.Domain P.I {x} :=
    ⟨G.family.1,isCompact_singleton,singleton_subset_iff.mpr (G.inside (interior_subset hx))⟩
  obtain ⟨A,hA,ha⟩ := FibreShape.profile_bound hd G.family
  obtain ⟨B,hB,hb⟩ := gate_bound (ShapeAngle.frame G.family (hd.inside (mem_singleton x))) rfl
  refine ⟨((1+B)*A + (1+B)*A) + (B*A+B*A),by positivity,?_⟩
  filter_upwards [ha,hb,self_mem_nhdsWithin,Strip.log_pos] with h he hf hh hl ρ hr z w
  have hz : Strip.InBand h (0,w) := by simp only [Strip.InBand,abs_zero]; positivity
  have hi (u : ℝ) (hu : Strip.InBand h (u,w)) :
      PoleSource.Control (PoleSource.axial_coeff G u w) (ρ,h) (((1+B)*A + (1+B)*A) + (B*A+B*A)) := by
    rw [axial_formula]
    have hg := hf ρ u hu
    exact (hg.one_sub.mul (he ρ hr _ hz)).add (hg.mul (he ρ hr _ hu))
  by_cases hu : Strip.InBand h (z,w)
  · exact hi z hu
  apply (hi 0 hz).congr
  rw [axial_at_zero,axial_formula]
  filter_upwards [gate_off hh hl (lt_of_not_ge hu) ρ] with q hq
  simp [hq]

lemma axial_multiplier_pair (hx : x ∈ interior G.K) (E : Anchor R L N D W) :
    ∃ A > 0, ∀ᶠ i in R.l, ∀ z w,
      Pair (FibreMultiplier.value (G.Y x) (R.h i) z w) (FibreMultiplier.value (G.Y x) (W i) z w) (lag (R.h i) (W i)) A := by
  obtain ⟨C,hC,hb⟩ := axial_coefficient hx
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [across (R := R) hb,E.local_mem,
    R.down.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4))] with i hi ht hh z w
  exact compare (F := PoleSource.axial_coeff G z w) (x := x) hh ht hC (fun y hy => hi y hy x (mem_singleton x) z w)
end Corner.SpinSource

-- Fibre-weighted version of Resonant.SpinSource.Waves
namespace Corner.SpinSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
open Strip (Plane)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor across inside band)
open SpinMoment (lag)
open ShapeStrip (AxialBlock)
open SlowSource (rhs partner)
open PoleSource (Pair Sources formula at_zero profile_bound gate_bound gate_off axial_envelope axial_controlled
  restore unit_of_frame)
open ShapeFrame (axial_waves)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
  {P : Revolution} {G : AxialBlock v P} {x y z s : ℝ} {f g u w : Wave}

lemma axial_uniform (hx : x ∈ interior G.K) (H : Hit R (G.levels x) N D) :
    ∃ C > 0, ∀ᶠ i in R.l, ∀ h ∈ band (R.h i),
      PairFrame v (G.Y x) (G.levels x) h (N i) (D i) (axial_waves G x h (N i) (D i)) ∧
      ∀ z w, PoleSource.Control (axial_envelope G (N i) (D i) z w) (x,h) C := by
  have hk : {x} ⊆ interior G.K := singleton_subset_iff.mpr hx
  have hm := G.torus (interior_subset hx)
  have hw := ShapeExpansion.axial_waves hx
  obtain ⟨c,hc,_,_,ε,hε,_,hs,_,_,_,hb⟩ := ShapeExpansion.axial_bounds G {x} isCompact_singleton hk
  obtain ⟨A,hA,ha⟩ := hb 0 0 0 0
  obtain ⟨B,hB,hb'⟩ := hb 0 0 0 1
  obtain ⟨C,hC,hd⟩ := hb 0 0 1 0
  refine ⟨A+B+C,by positivity,?_⟩
  filter_upwards [across (R := R) ha,across (R := R) hb',across (R := R) hd,
    SpinCenter.near hm.2.1 hw H hc,SpinCenter.all_high H,across (R := R) (frequency hm.1),
    across (R := R) (Ioo_mem_nhdsGT hε)] with i h₀ h₁ h₂ he hi hv ht h hh
  have hl := he h hh
  have hn := hi h hh
  have hx' := mem_singleton x
  obtain ⟨hf,hg⟩ := (hs x hx' _ (ht _ hh)).2 _ _ hl hn
  exact ⟨hf,axial_controlled (G := G) (n := N i) (m := D i) hg
    (h₀ _ hh _ hx' _ _ hl hn) (h₁ _ hh _ hx' _ _ hl hn) (h₂ _ hh _ hx' _ _ hl hn)
    hA hB hC (hv _ hh _ hn)⟩

lemma axial_waves_pair (hx : x ∈ interior G.K) (H : Hit R (G.levels x) N D)
    (E : Anchor R (G.levels x) N D W) :
    ∃ A > 0, ∀ᶠ i in R.l,
      let u := axial_waves G x (R.h i) (N i) (D i)
      let w := axial_waves G x (W i) (N i) (D i)
      PoleSource.Unit u ∧ PoleSource.Unit w ∧ ∀ z a, Pair (u z a) (w z a) (lag (R.h i) (W i)) A := by
  obtain ⟨C,hC,hc⟩ := axial_uniform hx H
  obtain ⟨B,hB,hb⟩ := fast (axial_rapid G.cal.smooth G.cal.tail) 0
  refine ⟨2*C+B,by positivity,?_⟩
  filter_upwards [hc,E.local_mem,
    R.down.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4))] with i hi ht hh
  refine ⟨unit_of_frame (hi _ (inside _)).1,unit_of_frame (hi _ ht).1,fun z a => ?_⟩
  have hv := hb z a
  rw [pow_zero,one_mul] at hv
  exact restore (Orbit.phase_norm (-(N i*a))) (compare (F := axial_envelope G (N i) (D i) z a)
    (x := x) hh ht hC (fun y hy => (hi y hy).2 z a)) hv
end Corner.SpinSource

-- Fibre-weighted version of Resonant.SpinSource.Close
namespace Corner.SpinSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
open Strip (Plane)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor across inside band)
open SpinMoment (lag)
open ShapeStrip (AxialBlock)
open SlowSource (rhs partner)
open PoleSource (Pair Sources formula at_zero profile_bound gate_bound gate_off envelope controlled
  restore unit_of_frame)
open ShapeFrame (axial_waves)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
  {P : Revolution} {G : AxialBlock v P} {x y z s : ℝ} {f g u w : Wave}

lemma axial_close (hx : x ∈ interior G.K) (hd : SeparateDegrees v (G.Y x))
    (H : Hit R (G.levels x) N D) (E : Anchor R (G.levels x) N D W) :
    SpinCenter.AxialClose R v (G.Y x) (axial_waves G x) N D W := by
  obtain ⟨S,hs⟩ := Meridian.scale G.cal.1
  obtain ⟨A,hA,ha⟩ := axial_multiplier_pair hx E
  obtain ⟨B,hB,hb⟩ := axial_waves_pair hx H E
  have hC : 0 < 6*A*(2*B) := by positivity
  have ht := SpinForm.axial_stable hs hx G.cal (G.torus (interior_subset hx)).2.1 (ShapeExpansion.axial_waves hx)
    hd H E hC
  refine SpinMoment.axial_close E S hC (by unfold SpinForm.price; linarith [G.cal.a_pos]) ht ?_
  filter_upwards [ha,hb,ht] with i hm hw hi
  exact axial_source_at hA hB hi.left.valid hi.right.valid hm hw.1 hw.2.1 hw.2.2

lemma axial_high (hx : x ∈ interior G.K) (hd : SeparateDegrees v (G.Y x))
    (hi : AxialInteraction v (G.Y x) (G.levels x) (axial_waves G x)) :
    SpinZero.AxialHighReady v (G.Y x) (G.levels x) := by
  have hm := G.torus (interior_subset hx)
  intro ι R _ N D H
  exact SpinCenter.axial_high G.cal hm.1 hm.2.1 (ShapeExpansion.axial_waves hx) hd hi
    (fun _ _ _ _ _ H E => axial_close hx hd H E) R N D H
end Corner.SpinSource
