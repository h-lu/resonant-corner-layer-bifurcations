module
public import Resonant.FibreShape.Source
public import Resonant.PoleForm.Weight
public import Resonant.PoleForm.Patch
public import Resonant.PoleForm.Secant
public import Resonant.PoleForm.Coercive
public import Resonant.PoleInverse.Absorb
public import Resonant.PoleInverse.Endpoints
public import Resonant.PoleOrder.Identity

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.PoleForm.Weight
namespace Corner.PoleForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
include H₀

lemma axial_comparable :
    ∀ᶠ i in R.l, ∀ r ∈ uIcc x (Y i), ∀ h ∈ uIcc (R.h i) (T i),
      ∀ u : graph S.A, Rungs.weight (G.Y r) h u ≤ 2 * Rungs.weight (G.Y x) (R.h i) u := by
  apply every
  intro X₁ X₂ h
  have hx := axial_xpos H₀
  have ht := (((axial_scale H₀ h).mul (axial_shape H₀ h)).pow 2)
  rw [one_mul] at ht
  filter_upwards [R.pos,ht.eventually (ge_mem_nhds
    (show x^2 < 2*x^2 by nlinarith))] with i hi he u
  apply weight_le
  change (X₂ i*X₁ i)^2 ≤ 2*(R.h i*x)^2
  change (X₂ i/R.h i*X₁ i)^2 ≤ 2*x^2 at he
  rw [div_mul_eq_mul_div,div_pow,div_le_iff₀ (by positivity)] at he
  exact he.trans_eq (by ring)
omit H₀
end Corner.PoleForm

-- Fibre-weighted version of Resonant.PoleForm.Patch
namespace Corner.PoleForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)

def axial_correction (G : AxialBlock v P) (u : graph S.A) (p : Plane) :=
  energy (Strip.patch S (G.Y p.1) p.2) u
include H₀ hs

lemma axial_regular (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r ∈ K, ∀ u : graph S.A,
      PoleSource.Control (axial_correction G u) (r,h) (ε * Rungs.weight (G.Y r) h u) := by
  obtain ⟨k,A,_,ha⟩ := ShapePotential.axial_tested (axial_inside H₀) (PoleSource.axial_domain H₀).compact hs
  obtain ⟨B,_,hb⟩ := ShapeSpeed.axial_compact_factor G
  filter_upwards [ha,G.open_at,self_mem_nhdsWithin,
    (GroundForm.tiny A B k).eventually (ge_mem_nhds hε)] with h he ho hh ht r hr u
  have hi := interior_subset (axial_inside H₀ hr)
  have hm := G.smooth (G.inside hi)
  have hl := hb r hi
  have hu := ho r (axial_inside H₀ hr)
  have hf := mul_le_mul_of_nonneg_right ht (Rungs.weight_nn (G.Y r) h u)
  have hh' : 0 ≤ h := le_of_lt hh
  refine ⟨(tested_energy hm hh' hl (he r hr).1 u).trans hf,fun τ => ?_⟩
  exact ⟨_,ShapeSpeed.axial_patch_deriv (q := (r,h)) hu u τ,
    (tested_energy hm hh' hl ((he r hr).2 τ) u).trans hf⟩

lemma axial_patch_small (hε : 0 < ε) :
    ∀ᶠ i in R.l, ∀ u : graph S.A,
      |axial_correction G u (x,R.h i)| ≤ ε * Rungs.weight (G.Y x) (R.h i) u := by
  filter_upwards [R.down.eventually (axial_regular H₀ hs hε)] with i hi u
  exact (hi x H₀.mem u).val

lemma axial_patch_diff (hε : 0 < ε) :
    ∀ᶠ i in R.l, ∀ u : graph S.A,
      |axial_correction G u (Y i,T i) - axial_correction G u (x,R.h i)| ≤
        ε * |Y i-x| * Rungs.weight (G.Y x) (R.h i) u := by
  obtain ⟨A,hA,ha⟩ := PoleSource.axial_rectangle (Z := ℝ) H₀
  have hd : 0 < ε/(2*A) := by positivity
  filter_upwards [ha,axial_comparable (S := S) H₀,axial_stage H₀,
    PoleSource.axial_small H₀ (axial_regular H₀ hs hd)] with i hi he hk ht u
  have hu := Rungs.weight_nn (G.Y x) (R.h i) u
  refine (hi (axial_correction G u) ((ε/(2*A))*(2 * Rungs.weight (G.Y x) (R.h i) u))
    (by positivity) ?_).trans_eq ?_
  · intro r hr h hh τ
    obtain ⟨d,h₁,h₂⟩ := (ht _ hh _ (hk hr) u).slope τ
    exact ⟨d,h₁,h₂.trans (mul_le_mul_of_nonneg_left (he _ hr _ hh u) hd.le)⟩
  field_simp
  <;> ring
end Corner.PoleForm

-- Fibre-weighted version of Resonant.PoleForm.Secant
namespace Corner.PoleForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)

def axial_changeOp (S : Scale) (G : AxialBlock v P) (x y h t : ℝ) (m : ℕ) :=
  operator S (G.Y y) t m - operator S (G.Y x) h m

lemma axial_split (G : AxialBlock v P) (hx : 0 < x) (hh : 0 < h) (hy : y-x ≠ 0)
    (t : ℝ) (m : ℕ) (u : graph S.A) :
    energy (axial_changeOp S G x y h t m) u =
      (y-x) * main (G.Y x) h (rate x y (h*x) (t*y))
        (((t*m)^2-(h*m)^2)/(y-x)) u +
      (axial_correction G u (y,t) - axial_correction G u (x,h)) := by
  have he : energy (axial_changeOp S G x y h t m) u =
      energy (operator S (G.Y y) t m) u - energy (operator S (G.Y x) h m) u := by
    rw [energy,axial_changeOp,sub_apply,inner_sub_right,Complex.sub_re]; rfl
  rw [he,expand,expand,Rungs.central_eq,Rungs.central_eq,main,angularEnergy]
  simp only [show ∀ r, (G.Y r).ρ = r from fun _ => rfl,rate,dilation,axial_correction]
  field_simp
  ring
include H₀ hs

lemma axial_approximation (ht : Tendsto (fun i => (R.h i*D₀ i)^2) R.l (𝓝 μ))
    (hε : 0 < ε) :
    ∀ᶠ i in R.l, ∀ u : graph S.A,
      |energy (axial_changeOp S G x (Y i) (R.h i) (T i) (D₀ i)) u -
        (Y i-x) * main (G.Y x) (R.h i) (2*(1-s)/x) (-2*s/x*μ) u| ≤
        ε * |Y i-x| * Rungs.weight (G.Y x) (R.h i) u := by
  have h₁ := ((axial_horizontal_limit H₀).sub_const (2*(1-s)/x)).abs
  have h₂ := ((axial_vertical_limit H₀ ht).sub_const (-2*s/x*μ)).abs
  have h₃ := h₁.add h₂
  rw [sub_self,sub_self,abs_zero,zero_add] at h₃
  filter_upwards [h₃.eventually (ge_mem_nhds (half_pos hε)),axial_apart H₀,R.pos,
    axial_patch_diff H₀ hs (half_pos hε)] with i he hh hp hi u
  rw [axial_split G (axial_xpos H₀) hp hh,add_sub_right_comm,← mul_sub,main_sub]
  refine (abs_add_le ..).trans ((add_le_add (b := |Y i-x| * (ε/2 * Rungs.weight (G.Y x) (R.h i) u)) ?_ (hi u)).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((main_bound ..).trans
      (mul_le_mul_of_nonneg_right he (Rungs.weight_nn ..))) (abs_nonneg _)
  exact le_of_eq (by ring)
omit H₀ hs
include H₀ hs

theorem axial_difference (ht : Tendsto (fun i => (R.h i*D₀ i)^2) R.l (𝓝 μ)) :
    ∃ C > 0, ∀ᶠ i in R.l, Difference (G.Y x) (R.h i)
      (axial_changeOp S G x (Y i) (R.h i) (T i) (D₀ i)) (Y i-x) C := by
  refine ⟨1+(|2*(1-s)/x|+|-2*s/x*μ|),by positivity,?_⟩
  filter_upwards [axial_approximation H₀ hs ht one_pos,PoleSource.axial_allowed H₀] with i he hi
  exact estimate (symmetric_sub (hi.2.valid.symm S _) (hi.1.valid.symm S _)) he
end Corner.PoleForm

-- Fibre-weighted version of Resonant.PoleForm.Coercive
namespace Corner.PoleForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
include H₀ hs in

lemma axial_coercive : ∀ᶠ i in R.l, Coercive S (G.Y x) (R.h i) := by
  filter_upwards [axial_patch_small H₀ hs (by norm_num : 0 < (1:ℝ)/2)] with i hi m u
  rw [normE_sq,expand]
  have ht := (abs_le.mp (hi u)).1
  simp only [axial_correction,Rungs.weight,Rayleigh.mass] at ht
  rw [Rungs.weight,Rayleigh.mass]
  linarith only [ht,mul_le_mul_of_nonneg_right (le_abs_self S.d) (sq_nonneg ‖J S.A u‖),
    mul_nonneg (sq_nonneg (R.h i*m)) (sq_nonneg ‖J S.A u‖)]
end Corner.PoleForm

-- Fibre-weighted version of Resonant.PoleInverse.Absorb
namespace Corner.PoleInverse
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g f₁ f₂ g₁ g₂ : Wave} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
open ModeLocal (place Equation represented)
open ModeProduct (solve moment)
open PoleGap (Wide degree)
open PoleSource (force Sources)
open Quartic (Gap)
open PoleForm (changeOp Coercive cost cost_pos Difference)
variable {Q : Op S} {M' : Cylinder} {u₁ u₂ : graph S.A}
include H₀

lemma axial_small (S : Scale) (ha : 0 < A) (hb : 0 < B) (hε : 0 < ε) :
    ∀ᶠ i in R.l, loss S * |Y i-x| / (R.h i)^4 * (Real.sqrt period*A+B) ≤ ε/(1+ε) := by
  obtain ⟨C,hC,hc⟩ := H₀.dist
  have ht := ((R.zero.const_mul C).const_mul (loss S)).mul_const (Real.sqrt period*A+B)
  rw [mul_zero,mul_zero,zero_mul] at ht
  have hl := loss_pos S
  filter_upwards [hc,R.pos,ht.eventually (ge_mem_nhds (by positivity :
    (0:ℝ) < ε/(1+ε)))] with i hi hp he
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hi.2 hl.le).trans_eq (by ring)
end Corner.PoleInverse

-- Fibre-weighted version of Resonant.PoleInverse.Endpoints
namespace Corner.PoleInverse
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g f₁ f₂ g₁ g₂ : Wave} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
open ModeLocal (place Equation represented)
open ModeProduct (solve moment)
open PoleGap (Wide degree)
open PoleSource (axial_force Sources)
open Quartic (Gap)
open PoleForm (axial_changeOp Coercive cost cost_pos Difference)
variable {Q : Op S} {M' : Cylinder} {u₁ u₂ : graph S.A}
variable {κ ν : Bool}

def axial_vector (S : Scale) (G : AxialBlock v P) (κ τ : Bool) (x h : ℝ) (n m : ℕ) :=
  state S v (G.Y x) h (degree κ m) (axial_force G τ x h n m)

def axial_amount (G : AxialBlock v P) (κ τ : Bool) (x h : ℝ) (n m : ℕ) :=
  moment v (G.Y x) h (degree κ m) (axial_force G τ x h n m)
include H₀

lemma axial_degree_limit (κ : Bool) :
    Tendsto (fun i => (R.h i*degree κ (D i))^2) R.l (𝓝 (energyLimit v s κ)) := by
  cases κ
  · simp [degree,energyLimit]
    exact tendsto_const_nhds
  have he := H₀.track.second.const_mul 4
  refine he.congr' ?_
  filter_upwards with i
  simp only [degree,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat]
  ring
include hs

lemma axial_variation (κ : Bool) :
    ∃ B > 0, ∀ᶠ i in R.l, Difference (G.Y x) (R.h i)
      (axial_changeOp S G x (Y i) (R.h i) (T i) (degree κ (D i))) (Y i-x) B :=
  PoleForm.axial_difference H₀ hs (axial_degree_limit H₀ κ)

lemma axial_equations (κ τ : Bool) :
    ∀ᶠ i in R.l,
      Solution v (G.Y x) (R.h i) (degree κ (D i)) (axial_force G τ x (R.h i) (N i) (D i))
        (axial_vector S G κ τ x (R.h i) (N i) (D i)) ∧
      Solution v (G.Y (Y i)) (T i) (degree κ (D i)) (axial_force G τ (Y i) (T i) (N i) (D i))
        (axial_vector S G κ τ (Y i) (T i) (N i) (D i)) := by
  obtain ⟨_,_,ha⟩ := PoleSource.axial_sources H₀
  filter_upwards [ha,PoleSource.axial_allowed H₀] with i he hi
  exact ⟨solution hs G.cal hi.1.valid (gap_of hi.1 κ) (he τ).left,
    solution hs G.cal hi.2.valid (gap_of hi.2 κ) (he τ).right⟩

theorem axial_close (κ τ : Bool) (hε : 0 < ε) :
    ∀ᶠ i in R.l,
      let u := axial_vector S G κ τ x (R.h i) (N i) (D i)
      let w := axial_vector S G κ τ (Y i) (T i) (N i) (D i)
      normE (G.Y x) (R.h i) (w-u) ≤ ε * (1 + normE (G.Y x) (R.h i) u) := by
  obtain ⟨A,hA,ha⟩ := PoleSource.axial_sources H₀
  obtain ⟨B,hB,hb⟩ := axial_variation H₀ hs κ
  filter_upwards [ha,hb,PoleSource.axial_allowed H₀,axial_equations H₀ hs κ τ,H₀.wide,
    PoleForm.axial_coercive H₀ hs,R.scale,axial_small H₀ S hA hB hε] with i he hf hi hu hw hc hh ht
  exact compare hs G.cal hi.1.valid (gap_of hi.1 κ) (hw κ) hc hh.2 hu.1 hu.2
    (he τ) hA hB hf hε ht
end Corner.PoleInverse

-- Fibre-weighted version of Resonant.PoleOrder.Identity
namespace Corner.PoleOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g f₁ f₂ g₁ g₂ : Wave} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
open ModeLocal (place Equation represented)
open ModeProduct (solve moment)
open PoleGap (Wide degree)
open PoleSource (force Sources)
open Quartic (Gap)
open PoleForm (changeOp Coercive cost cost_pos Difference)
variable {Q : Op S} {M' : Cylinder} {u₁ u₂ : graph S.A}
variable {κ ν : Bool}
variable {V W U₀ U₁ U₂ : ι → ℝ} {E₀ : ι → ℝ} {Z : ι → graph S.A}
open PoleInverse (Solution vector axial_amount energyLimit)
open PoleForm (main)

def axial_sec (G : AxialBlock v P) (κ τ : Bool) (x y h t : ℝ) (n m : ℕ) :=
  period * (axial_amount G κ τ y t n m - axial_amount G κ τ x h n m) / (y-x)
end Corner.PoleOrder
