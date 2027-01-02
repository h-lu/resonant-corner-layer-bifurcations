module
public import Resonant.FibreShape.Expansion
public import Resonant.SlowField.Approx
public import Resonant.SlowField.Remainder
public import Resonant.SlowField.Path
public import Resonant.SlowField.Interpolation
public import Resonant.SlowField.Components
public import Resonant.SlowField.Regular
public import Resonant.SlowWindow.Result
public import Resonant.PoleGap.Block

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.SlowField.Approx
namespace Corner.SlowField
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip (AxialBlock)
open ShapeODE (Growing Profile Sector)
open ShapePeel (sample)
open SlowEnergy (root_pos root_zero root_power delta Thin)
open SlowEnergy renaming root → tenth
open FlatForm (wt)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {B : AxialBlock v P} {S : Scale} {M : Cylinder}
  {I : Set ℝ} {i j : Axis} {n m k l : ℕ} {F : Profile} {d : ℤ}
  {A : ℕ → Profile} {Z : ShapePencil.Entries} {ρ z h x C ε t : ℝ}
  {ι : Type} {R : Regime ι} {p : ι → Plane} {a w : ι → ℝ}

def axial_approx (B : AxialBlock v P) (i j : Axis) (A : ℕ → Profile) (n : ℕ) (ρ h z x : ℝ) :=
  scale h i j * (switch (B.Y ρ) h z * (h * partialSum A n ρ h z x))

lemma axial_approx_reg (hA : ∀ l, ShapePeel.Symbolic (interior B.K) (A l)) (hr : ρ ∈ interior B.K)
    (i j : Axis) (n : ℕ) (h z : ℝ) : ContDiff ℝ ∞ (axial_approx B i j A n ρ h z) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_const.mul (smooth hA hr _ _)))

lemma axial_approx_bound (hA : ∀ l, ShapePeel.Symbolic (interior B.K) (A l))
    (hr : ρ ∈ interior B.K) (i j : Axis) (k n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z x,
      |iteratedDeriv k (axial_approx B i j A n ρ h z) x| ≤ scale h i j * tenth h^9 / 2 := by
  filter_upwards [partial_bound hA isOpen_interior hr k n (by norm_num : (0:ℝ)<1/2),
    Strip.valid (B.torus (interior_subset hr)).1] with h hp hd z x
  have hv := hd.hp
  have hs := scale_pos hd.hp i j
  have hh := root_pos hd.hp
  obtain ⟨hw,hw'⟩ := hd.sw z
  unfold axial_approx
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,
    abs_mul,abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg hw,abs_of_pos hd.hp]
  by_cases hz : |z| ≤ 2*Rlog h
  · refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hw') hs.le).trans ?_
    have he : h = tenth h^9 * tenth h := by rw [← pow_succ,root_power hd.hp.le]
    calc
      _ = scale h i j * tenth h^9 *
          (tenth h * |iteratedDeriv k (partialSum A n ρ h z) x|) := by
            nth_rw 2 [he]
            ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hp _ hz x) (by positivity)).trans_eq (by ring)
  rw [hd.off (le_of_not_ge hz),zero_mul,mul_zero]
  positivity
end Corner.SlowField

-- Fibre-weighted version of Resonant.SlowField.Remainder
namespace Corner.SlowField
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip (AxialBlock)
open ShapeODE (Growing Profile Sector)
open ShapePeel (sample)
open SlowEnergy (root_pos root_zero root_power delta Thin)
open SlowEnergy renaming root → tenth
open FlatForm (wt)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {B : AxialBlock v P} {S : Scale} {M : Cylinder}
  {I : Set ℝ} {i j : Axis} {n m k l : ℕ} {F : Profile} {d : ℤ}
  {A : ℕ → Profile} {Z : ShapePencil.Entries} {ρ z h x C ε t : ℝ}
  {ι : Type} {R : Regime ι} {p : ι → Plane} {a w : ι → ℝ}

def axial_field (B : AxialBlock v P) (S : Scale) (i j : Axis) (ρ h z x : ℝ) :=
  Strip.correction S (B.Y ρ) h i j (z,x)

def axial_error (B : AxialBlock v P) (S : Scale) (i j : Axis) (A : ℕ → Profile) (n : ℕ)
    (ρ h z : ℝ) := axial_field B S i j ρ h z - axial_approx B i j A n ρ h z

lemma axial_error_eq (hh : 0 < h) (B : AxialBlock v P) (S : Scale) (i j : Axis)
    (A : ℕ → Profile) (n : ℕ) (ρ z x : ℝ) :
    axial_error B S i j A n ρ h z x =
      scale h i j * ShapePeel.axial_discrepancy B S i j A n (ρ,h) (z,x) := by
  have he := scale_pos hh i j
  rw [axial_error,Pi.sub_apply,axial_approx,ShapePeel.axial_discrepancy,mul_sub]
  congr 1
  exact (mul_div_cancel₀ _ he.ne').symm

lemma axial_error_bound (H : ShapePeel.AxialExpansion B Z) (hr : ρ ∈ interior B.K)
    (hs : S.L.potential = v.lower) (i j : Axis) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z x, |axial_error B S i j (Z i j) n ρ h z x| ≤ h^n := by
  obtain ⟨m,C,hC,hb⟩ := H.global_bound (singleton_subset_iff.mpr hr)
    isCompact_singleton hs i j n
  filter_upwards [hb,log_bound m hC one_pos,Ioc_mem_nhdsGT one_pos,SlowEnergy.small,
    Strip.valid (B.torus (interior_subset hr)).1] with h ht hl hh hp hd z x
  by_cases hz : InBand h (z,x)
  · rw [axial_error_eq hh.1,abs_mul,abs_of_pos (scale_pos hh.1 ..)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (scale_bound hh i j).2).trans
    apply (ht _ (mem_singleton ρ) (z,x)).trans
    have he : h ≤ tenth h := hp.2.2.1.symm.trans_le (pow_le_of_le_one hp.1.le hp.2.1 (by decide))
    have h₁ := (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ C*(1+|z|)^m)).trans (hl z hz)
    have hh' := hh.1
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₁ (pow_nonneg hh'.le n)).trans_eq (mul_one _))
    dsimp only
    exact le_of_eq (by ring)
  have he : switch (B.Y ρ) h z = 0 := hd.off (le_of_not_ge hz)
  have hp' := hh.1
  rw [axial_error,Pi.sub_apply,axial_field,(hd.corrected S i j).off _ hz,axial_approx,he,zero_mul,mul_zero,
    sub_zero,abs_zero]
  positivity

lemma axial_negligible (H : ShapePeel.AxialExpansion B Z) (hr : ρ ∈ interior B.K)
    (hs : S.L.potential = v.lower) (i j : Axis)
    (R : Regime ι) (z : ι → ℝ) (a : ℕ × ι → ℝ) :
    Cost (orders R) true (fun p => axial_error B S i j (Z i j) p.1 ρ (R.h p.2) (z p.2) (a p)) := by
  apply Cost.of_le (WaveBounds.powers R)
  apply eventually_orders.mpr
  filter_upwards with n
  filter_upwards [R.down.eventually (axial_error_bound H hr hs i j n)] with p hp
  rw [Real.norm_eq_abs]
  exact (hp _ _).trans (Real.le_norm_self _)
end Corner.SlowField

-- Fibre-weighted version of Resonant.SlowField.Path
namespace Corner.SlowField
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip (AxialBlock)
open ShapeODE (Growing Profile Sector)
open ShapePeel (sample)
open SlowEnergy (root_pos root_zero root_power delta Thin)
open SlowEnergy renaming root → tenth
open FlatForm (wt)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {B : AxialBlock v P} {S : Scale} {M : Cylinder}
  {I : Set ℝ} {i j : Axis} {n m k l : ℕ} {F : Profile} {d : ℤ}
  {A : ℕ → Profile} {Z : ShapePencil.Entries} {ρ z h x C ε t : ℝ}
  {ι : Type} {R : Regime ι} {p : ι → Plane} {a w : ι → ℝ}

lemma axial_pull (hr : ρ ∈ interior B.K) (hs : S.L.potential = v.lower) (i j : Axis)
    (R : Regime ι) (z a : ι → ℝ) (n : ℕ) :
    Mixed.Path R (fun _ => 0) false n (fun p t => axial_field B S i j ρ (R.h p) (z p) (t+a p)) := by
  have hd : ∀ᶠ _ in R.l, ρ ∈ interior B.K := Eventually.of_forall fun _ => hr
  have hh := ShapeBox.axial_fields (R := R) (d := fun _ => ρ) hd hs i j (fun p => (z p,a p)) n
  have he : ContDiff ℝ ∞ embed := by unfold embed; fun_prop
  apply (ShapeRead.pre_path (u := embed) he.contDiffAt rfl hh).congr
  filter_upwards with p
  filter_upwards with t
  simp [OperatorJets.axial_shifted,embed,ShapeBox.shift,axial_field,Prod.mk_add_mk]

lemma axial_field_path (hr : ρ ∈ interior B.K) (hs : S.L.potential = v.lower) (i j : Axis)
    (R : Regime ι) (z a : ι → ℝ) (n : ℕ) :
    Mixed.Path R a false n (fun p => axial_field B S i j ρ (R.h p) (z p)) := by
  have hh := axial_pull hr hs i j R z a n
  refine Run.of_iterated ?_ ?_
  · filter_upwards [R.down.eventually (Strip.valid (B.torus (interior_subset hr)).1)] with p hp
    exact ((hp.corrected S i j).smooth.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  intro k hk
  apply Cost.of_le (hh.iterated k hk)
  filter_upwards with p
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_comp_add_const,
    zero_add,le_refl]

lemma axial_approx_path (hA : ∀ l, ShapePeel.Symbolic (interior B.K) (A l))
    (hr : ρ ∈ interior B.K) (i j : Axis) (R : Regime ι) (z : ι → ℝ)
    (a : ℕ × ι → ℝ) (n : ℕ) :
    Mixed.Path (orders R) a false n
      (fun p => axial_approx B i j A p.1 ρ (R.h p.2) (z p.2)) := by
  apply Run.of_iterated (Eventually.of_forall fun _ => (axial_approx_reg hA hr _ _ _ _ _).contDiffAt)
  intro k _
  apply Cost.of_le (Cost.const _ (1:ℝ))
  apply eventually_orders.mpr
  filter_upwards with l
  filter_upwards [R.down.eventually (axial_approx_bound hA hr i j k l),R.scale,
    R.down.eventually SlowEnergy.small] with p ht hh hs
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,Real.norm_of_nonneg zero_le_one]
  apply (ht _ _).trans
  have hp := pow_le_one₀ hs.1.le hs.2.1 (n := 9)
  linarith only [hp,mul_le_of_le_one_left (pow_nonneg hs.1.le 9) (scale_bound hh i j).2]
end Corner.SlowField

-- Fibre-weighted version of Resonant.SlowField.Interpolation
namespace Corner.SlowField
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip (AxialBlock)
open ShapeODE (Growing Profile Sector)
open ShapePeel (sample)
open SlowEnergy (root_pos root_zero root_power delta Thin)
open SlowEnergy renaming root → tenth
open FlatForm (wt)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {B : AxialBlock v P} {S : Scale} {M : Cylinder}
  {I : Set ℝ} {i j : Axis} {n m k l : ℕ} {F : Profile} {d : ℤ}
  {A : ℕ → Profile} {Z : ShapePencil.Entries} {ρ z h x C ε t : ℝ}
  {ι : Type} {R : Regime ι} {p : ι → Plane} {a w : ι → ℝ}

lemma axial_flat (H : ShapePeel.AxialExpansion B Z) (hr : ρ ∈ interior B.K)
    (hs : S.L.potential = v.lower) (i j : Axis) (R : Regime ι) (z x : ι → ℝ) (k : ℕ) :
    Cost (orders R) true (fun p => iteratedDeriv k
      (axial_error B S i j (Z i j) p.1 ρ (R.h p.2) (z p.2)) (x p.2)) := by
  let F := fun p : ℕ × ι => axial_error B S i j (Z i j) p.1 ρ (R.h p.2) (z p.2)
  have hc : JetPull.Controlled (orders R) (fun p => x p.2) F := by
    intro w _ n
    exact (axial_field_path hr hs i j (orders R) (fun p => z p.2) w n).sub
      (axial_approx_path (H.reg i j) hr i j R z w n)
  have he := JetPull.upgrade hc (fun w _ => axial_negligible H hr hs i j R z w) k
  apply Cost.of_le (he.iterated k le_rfl)
  exact Eventually.of_forall fun p => (norm_iteratedFDeriv_eq_norm_iteratedDeriv ..).symm.le

lemma axial_remainder_bound (H : ShapePeel.AxialExpansion B Z) (hr : ρ ∈ interior B.K)
    (hs : S.L.potential = v.lower) (i j : Axis) (R : Regime ι) (z x : ι → ℝ) (k : ℕ) :
    ∃ n, ∀ᶠ p in R.l, |iteratedDeriv k (axial_error B S i j (Z i j) n ρ (R.h p) (z p)) (x p)| ≤
      scale (R.h p) i j * tenth (R.h p)^9 / 2 := by
  have ht := (axial_flat H hr hs i j R z x k) 4
  obtain ⟨n,hn⟩ := (eventually_orders.mp ht).exists
  refine ⟨n,?_⟩
  filter_upwards [hn,R.scale,R.down.eventually SlowEnergy.small,
    R.zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))] with p he hh hp hv
  rw [Real.norm_eq_abs] at he
  apply he.trans
  change R.h p ^ (4:ℝ) ≤ _
  have hs' : R.h p ≤ tenth (R.h p)^9 := hp.2.2.1.symm.trans_le
    (pow_le_pow_of_le_one hp.1.le hp.2.1 (by decide))
  have hx := mul_le_mul (scale_bound hh i j).1 hs' hh.1.le (scale_pos hh.1 i j).le
  rw [show (4:ℝ) = (4:ℕ) by norm_num,Real.rpow_natCast]
  linarith only [hx,mul_le_mul_of_nonneg_left hv (pow_nonneg hh.1.le 3)]
end Corner.SlowField

-- Fibre-weighted version of Resonant.SlowField.Components
namespace Corner.SlowField
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip (AxialBlock)
open ShapeODE (Growing Profile Sector)
open ShapePeel (sample)
open SlowEnergy (root_pos root_zero root_power delta Thin)
open SlowEnergy renaming root → tenth
open FlatForm (wt)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {B : AxialBlock v P} {S : Scale} {M : Cylinder}
  {I : Set ℝ} {i j : Axis} {n m k l : ℕ} {F : Profile} {d : ℤ}
  {A : ℕ → Profile} {Z : ShapePencil.Entries} {ρ z h x C ε t : ℝ}
  {ι : Type} {R : Regime ι} {p : ι → Plane} {a w : ι → ℝ}

lemma axial_along (H : ShapePeel.AxialExpansion B Z) (hr : ρ ∈ interior B.K)
    (hs : S.L.potential = v.lower) (i j : Axis) (R : Regime ι) (z x : ι → ℝ) (k : ℕ) :
    ∀ᶠ p in R.l, |delta k (Strip.correction S (B.Y ρ) (R.h p) i j) (z p,x p)| ≤
      GroundForm.scale (R.h p) (tenth (R.h p)^9) i j := by
  obtain ⟨n,hn⟩ := axial_remainder_bound H hr hs i j R z x k
  filter_upwards [hn,R.down.eventually (axial_approx_bound (H.reg i j) hr i j k n),
    R.down.eventually (Strip.valid (B.torus (interior_subset hr)).1)] with p hp ha hd
  have hu : ContDiff ℝ ∞ (axial_field B S i j ρ (R.h p) (z p)) :=
    (hd.corrected S i j).smooth.comp (contDiff_const.prodMk contDiff_id)
  have ht := axial_approx_reg (H.reg i j) hr i j n (R.h p) (z p)
  rw [axial_error,iteratedDeriv_sub (hu.contDiffAt.of_le (by simp))
    (ht.contDiffAt.of_le (by simp))] at hp
  rw [delta_eq (hd.corrected S i j)]
  have hb := ha (z p) (x p)
  have he := add_le_add hp hb
  rw [add_halves] at he
  have hh := (abs_sub_le (iteratedDeriv k (axial_field B S i j ρ (R.h p) (z p)) (x p))
    (iteratedDeriv k (axial_approx B i j (Z i j) n ρ (R.h p) (z p)) (x p)) (0:ℝ))
  rw [sub_zero,sub_zero] at hh
  replace hh := hh.trans he
  exact hh.trans_eq (by unfold scale GroundForm.scale; ring)

lemma axial_component (hr : ρ ∈ interior B.K) (hs : S.L.potential = v.lower)
    (i j : Axis) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p,
      |delta k (Strip.correction S (B.Y ρ) h i j) p| ≤
      GroundForm.scale h (tenth h^9) i j := by
  obtain ⟨_,H⟩ := ShapePeel.axial_expand B
  have he := axial_along H hr hs i j regime (fun p => p.2.1) (fun p => p.2.2) k
  filter_upwards [eventually_comap.mp he] with h hh p
  exact hh (h,p) rfl
end Corner.SlowField

-- Fibre-weighted version of Resonant.SlowField.Regular
namespace Corner.SlowField
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip (AxialBlock)
open ShapeODE (Growing Profile Sector)
open ShapePeel (sample)
open SlowEnergy (root_pos root_zero root_power delta Thin)
open SlowEnergy renaming root → tenth
open FlatForm (wt)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {B : AxialBlock v P} {S : Scale} {M : Cylinder}
  {I : Set ℝ} {i j : Axis} {n m k l : ℕ} {F : Profile} {d : ℤ}
  {A : ℕ → Profile} {Z : ShapePencil.Entries} {ρ z h x C ε t : ℝ}
  {ι : Type} {R : Regime ι} {p : ι → Plane} {a w : ι → ℝ}

theorem axial_regular (hr : ρ ∈ interior B.K) (hs : S.L.potential = v.lower) :
    SlowEnergy.Regular S (B.Y ρ) := by
  intro n
  have ht := eventually_all.mpr fun k : Fin (n+1) => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => axial_component hr hs i j k.val
  filter_upwards [ht] with h hh k hk
  exact hh ⟨k,Nat.lt_succ_of_le hk⟩
end Corner.SlowField

-- Fibre-weighted version of Resonant.SlowWindow.Result
namespace Corner.SlowWindow
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}
open SlowEnergy (angle size speed root_pos size_nn wave_le vertical)
open SlowEnergy renaming root → tenth
open Orbit
variable {φ : Orbit.Plane → ℂ}
open Away (Regime)
variable {ι : Type} {R : Regime ι} {X Y Z : ι → ℝ} {d e₁ e₂ : ℤ} {U V W : ι → Wave} {N : ι → ℕ}
open SlowSup GroundSlice SmallBand
open GroundBand (margin margin_pos)
open SlowEnergy (Thin price price_nn)
open SlowProject
open Carrier (Radial Circular forcingLine)
variable {F₀ G₀ : Line} {a₀ a₁ : ℝ → ℂ} {D₀ D₁ : ι → ℝ → ℂ} {P Q : ι → Wave}
open SlowSource
open Carrier (Response)
variable {m₀ : ι → ℕ} {p₀ : ℝ} {B₀ : ι → ℝ}
open SlowTrial (degree offset)
open Centers (drift drift_pos energy_eq)
open CubicDecay (Bounded Slow tone osc)
variable {P₀ : PhaseFamily} {A₀ : ι → ℂ}
open SlowDemod (Window)
variable {J₀ : Type} {T : Regime J₀} {F₁ : J₀ → ι}
open ShapeStrip (AxialBlock)
variable {P₁ : Revolution} {B₁ : AxialBlock v P₁}

theorem axial_estimates (hr : ρ ∈ interior B₁.K) : ∃ S, Estimates v S (B₁.Y ρ) := by
  obtain ⟨S,hs⟩ := Meridian.scale B₁.cal.lower
  exact ⟨S,B₁.cal,(B₁.torus (interior_subset hr)).1,Rungs.ground B₁.cal hs,
    SlowField.axial_regular hr hs⟩
end Corner.SlowWindow

-- Fibre-weighted version of Resonant.PoleGap.Block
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
open ShapeStrip (AxialBlock)
variable {P : Revolution} {G : AxialBlock v P}

lemma axial_setting (hr : ρ ∈ interior G.K) (hs : SeparateDegrees v (G.Y ρ)) :
    ∃ S, ModeGap.Setting v S (G.Y ρ) (G.levels ρ) (ShapeFrame.axial_waves G ρ) := by
  obtain ⟨S,hS⟩ := SlowWindow.axial_estimates hr
  exact ⟨S,hS,(G.torus (interior_subset hr)).2.1,ShapeExpansion.axial_waves hr,hs⟩

lemma axial_protected_ae (hi : ShapeInterval P.I K) (hk : K ⊆ interior G.K) :
    ∀ᵐ ρ ∂volume, ρ ∈ K → SeparateDegrees v (G.Y ρ) →
      Protected v (G.Y ρ) (G.levels ρ) := by
  obtain ⟨hi',a,b,hab,rfl⟩ := hi
  have hp : Icc a b ⊆ Ioi 0 := by
    intro ρ hr
    have ht := G.torus (interior_subset (hk hr))
    rw [mem_Ioi,← ht.2.2.1]
    exact ht.1.1
  obtain ⟨H,j,C,hH⟩ := InverseSquare.roots G.cal.a_pos hp measurableSet_Icc
    (ShapeExpansion.axial_centers ⟨hi',a,b,hab,rfl⟩ hk)
  filter_upwards [sparse H (Icc a b)] with ρ hx hr hs
  obtain ⟨S,D⟩ := axial_setting (hk hr) hs
  have he := (G.torus (interior_subset (hk hr))).2.2.1
  exact protect hH (M := G.Y ρ) (S := S) (ψ := ShapeFrame.axial_waves G ρ)
    (by rw [he]; exact D) (hp (left_mem_Icc.mpr hab.le))
    (by rwa [he]) (by rw [he]; exact hx hr)
end Corner.PoleGap
