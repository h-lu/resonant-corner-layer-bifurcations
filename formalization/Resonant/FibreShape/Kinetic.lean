module
public import Resonant.FibreShape.Speed
public import Resonant.ShapeOrder.Support
public import Resonant.ShapeOrder.Reduction
public import Resonant.ShapeKinetic.Chain
public import Resonant.ShapeKinetic.Change
public import Resonant.ShapeKinetic.Pure
public import Resonant.ShapeKinetic.Mixed

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ShapeOrder.Support
namespace Corner.ShapeOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundForm
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {m₁ m₂ : ℕ} {κ : Bool} {e : ℝ}
variable {F G H J : Family}
open ShapeSpeed

lemma axial_rate_smooth (H : B.Regular ρ h) (S : Scale) (σ : Bool) (i j : Axis) :
    ContDiff ℝ ∞ (axial_rate B S σ (ρ,h) i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hm : ContDiffAt ℝ ∞ (Function.uncurry (axial_matrix B S i j)) (path σ (ρ,h) 0,p) := by
    rw [basepoint]
    exact H.corrected_at S p i j
  have hh : ContDiffAt ℝ ∞ (Function.uncurry fun p : Plane =>
      fun t => axial_matrix B S i j (path σ (ρ,h) t) p) (p,0) :=
    hm.comp (f := fun q : Plane × ℝ => (path σ (ρ,h) q.2,q.1)) (p,0)
      (((smooth_path σ (ρ,h)).comp contDiff_snd).prodMk contDiff_fst).contDiffAt
  exact (hh.fderiv (g := fun _ => (0:ℝ)) (m := ∞) contDiffAt_const
    (by simp)).clm_apply contDiffAt_const

lemma axial_rate_slab (H : B.OpenAt ρ h) (S : Scale) (σ : Bool) (i j : Axis) :
    Slab h (axial_rate B S σ (ρ,h) i j) := by
  have hu : Tendsto (path σ (ρ,h)) (𝓝 0) (𝓝 (ρ,h)) := by
    simpa using (smooth_path σ (ρ,h)).continuous.tendsto 0
  refine ⟨axial_rate_smooth H.self_of_nhds S σ i j,fun z x => ?_,fun p hp => ?_⟩
  · apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hu.eventually H] with t ht
    exact (ht.corrected S i j).per z x
  have hs : ContinuousAt (fun q : Plane => 2*Rlog q.2) (ρ,h) :=
    continuousAt_const.mul ((OpTime.log_smooth H.self_of_nhds.hp).continuousAt.comp
      (f := Prod.snd) (x := (ρ,h)) continuousAt_snd)
  have he : (fun t => axial_matrix B S i j (path σ (ρ,h) t) p) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [hu.eventually H,hu.eventually
      (hs.eventually (gt_mem_nhds (lt_of_not_ge hp)))] with t ht hx
    exact (ht.corrected S i j).off _ (not_le_of_gt hx)
  exact he.deriv_eq.trans (deriv_const _ _)

def axial_system (B : AxialBlock v P) (S : Scale) (a : Option Bool) (q : Plane) : Array3 :=
  fun i j => trace a (axial_matrix B S i j) q

lemma axial_system_slab (H : B.OpenAt ρ h) (S : Scale) (a : Option Bool) (i j : Axis) :
    Slab h (axial_system B S a (ρ,h) i j) := by
  cases a with
  | none => exact H.self_of_nhds.corrected S i j
  | some σ => exact axial_rate_slab H S σ i j

lemma axial_system_symm (B : AxialBlock v P) (S : Scale) (a : Option Bool) (q : Plane) (i j : Axis) :
    axial_system B S a q i j = axial_system B S a q j i := by
  unfold axial_system
  rw [show axial_matrix B S i j = axial_matrix B S j i by funext p; exact corrected_symm S _ _ i j]
end Corner.ShapeOrder

-- Fibre-weighted version of Resonant.ShapeOrder.Reduction
namespace Corner.ShapeOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundForm
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {m₁ m₂ : ℕ} {κ : Bool} {e : ℝ}
variable {F G H J : Family}
open ShapeSpeed

def AxialSlots (B : AxialBlock v P) (S : Scale) (K : Set ℝ) :=
  ∀ i j, Strong K i j (axial_matrix B S i j)

lemma axial_tests_hold (hk : K ⊆ interior B.K)
    {k : ℕ} (hk' : 0 < k) (h : ∀ (a : Option Bool) (i j : Axis),
      TraceBounds K k i j (trace a (axial_matrix B S i j))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ a, Estimates t k k (axial_system B S a (ρ,t)) := by
  have hm := eventually_all.mpr fun a => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (h a i j).global
  filter_upwards [hm,B.open_at] with t ht ho ρ hr a
  have hu := axial_system_slab (ho ρ (hk hr)) S a
  exact ⟨by exact_mod_cast hk',hu,axial_system_symm B S a (ρ,t),fun i j => (ht a i j ρ hr (hu i j)).1,
    fun i j => (ht a i j ρ hr (hu i j)).2⟩

theorem axial_tested (hk : K ⊆ interior B.K) (hT : AxialSlots B S K) : AxialTestedBlock B K S := by
  have hh := eventually_all.mpr fun a => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (hT i j).traces a
  obtain ⟨k,hk',ht⟩ := ((eventually_gt_atTop 0).and hh).exists
  refine ⟨k,k,by exact_mod_cast hk',?_⟩
  filter_upwards [axial_tests_hold hk hk' ht] with h hh ρ hr
  exact ⟨hh ρ hr none,fun σ => hh ρ hr (some σ)⟩
end Corner.ShapeOrder

-- Fibre-weighted version of Resonant.ShapeKinetic.Chain
namespace Corner.ShapeKinetic
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapeAngle (base)

lemma axial_valid (hk : K ⊆ interior B.K) :
    ∀ᶠ y in tests K, ∀ᶠ q in 𝓝 y.1, ValidAt P q y.2 := by
  have D : ShapeSlide.Domain P.I B.K := ⟨B.family.1,B.compact,B.inside⟩
  obtain ⟨_,_,he⟩ := ShapeSlide.uniform D (volume_reg B.family)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [inside K,(ShapeOrder.shrink K).eventually (Metric.ball_mem_nhds (0:ℝ) hδ)]
    with y hy ht
  filter_upwards [continuousAt_fst.eventually (mem_interior_iff_mem_nhds.mp (hk hy.1)),
    (continuousAt_snd.mul continuousAt_const).eventually (isOpen_ball.eventually_mem ht)]
    with q hq hr
  exact (hb hr _ hq _).1
end Corner.ShapeKinetic

-- Fibre-weighted version of Resonant.ShapeKinetic.Change
namespace Corner.ShapeKinetic
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapeAngle (base)

def axial_potential (B : AxialBlock v P) : ShapeOrder.Family := fun q p =>
  (slide (width P) q p)^2 * pot (B.Y q.1) q.2 p - 2 * v.lower p.1

def axial_change (B : AxialBlock v P) (i j : Axis) : ShapeOrder.Family := fun q p =>
  outer (slide (zz P) q p) (normalRow P q p) i j - outer 1 Strip.normal i j +
  (outer (slide (xx P) q p) (tangentRow P q p) i j - outer (q.1^2) Strip.tangent i j) +
  outer (axial_potential B q p) val i j

lemma axial_rows (B : AxialBlock v P) (hp : InBand q.2 p) (hd : ValidAt P q p) :
    dZ (B.Y q.1) q.2 p = normalRow P q p ∧
    Band.nx (B.Y q.1) ⟨q.2,p,hp⟩ = tangentRow P q p := by
  constructor
  · change ![-rateZ (base P q.1) q.2 p,1,0] = _
    rw [hd.normal_rate]
    rfl
  change ![-(q.2*rateX (base P q.1) q.2 p),-(q.2*Strip.drift (base P q.1) p),1] = _
  rw [hd.tangent_rate,drift P q p,← mul_assoc q.2 p.1]
  rfl

lemma axial_change_eq (B : AxialBlock v P) (hp : InBand q.2 p) (hd : ValidAt P q p) (i j : Axis) :
    Band.change v (B.Y q.1) ⟨q.2,p,hp⟩ i j = axial_change B i j q p := by
  obtain ⟨hn,ht⟩ := axial_rows B hp hd
  have he : slide (width P) q p = valB (B.Y q.1) q.2 p :=
    Band.b_eq (B.Y q.1) ⟨q.2,p,hp⟩
  rw [Band.change,hn,ht,axial_change]
  congr 1
  change outer (fV (B.Y q.1) q.2 p) val i j - outer (2*v.lower p.1) val i j = _
  rw [outer,outer,outer,axial_potential,he,fV]
  ring

lemma axial_model (hk : K ⊆ interior B.K) (hs : S.L.potential = v.lower) (i j : Axis) :
    Agree K (axial_change B i j * gate * ShapeOrder.weighted i j) (ShapeSpeed.axial_matrix B S i j) := by
  have ho : ∀ᶠ y in tests K, B.OpenAt y.1.1 y.1.2 := by
    filter_upwards [inside K,(time K).eventually B.open_at] with y hy hh
    exact hh _ (hk hy.1)
  filter_upwards [axial_valid hk,ho] with y hy hh
  filter_upwards [hy,hh] with q hd hq
  simp only [Pi.mul_apply,ShapeOrder.weighted,ShapeSpeed.axial_matrix]
  by_cases hp : InBand q.2 y.2
  · have he := Band.restore hs (B.Y q.1) ⟨q.2,y.2,hp⟩ i j
    rw [axial_change_eq B hp hd] at he
    rw [he,mul_comm (axial_change _ _ _ _ _),← mul_assoc]
    rfl
  have he : gate q y.2 = 0 := hq.off (le_of_not_ge hp)
  rw [he,mul_zero,zero_mul,(hq.corrected S i j).off _ hp]
end Corner.ShapeKinetic

-- Fibre-weighted version of Resonant.ShapeKinetic.Pure
namespace Corner.ShapeKinetic
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapeAngle (base)
variable (hf : TorusFamily P) (D₀ : ShapeSlide.Domain P.I K)
include hf D₀

lemma axial_change01 (B : AxialBlock v P) : ShapeOrder.Pure K (-1) (axial_change B 0 1) := by
  have h₁ := (norm_cross hf D₀).neg
  have h₂ := ShapeOrder.Pure.high
    (((rated D₀ (xx_reg hf) false).mul (r_tangent hf D₀ false)).mul (r_shift hf D₀ false)) (-1)
  apply (h₁.add h₂).eq
  intro q p
  simp [axial_change,outer,normalRow,tangentRow,Strip.normal,Strip.tangent,val]

lemma axial_change11 (B : AxialBlock v P) : ShapeOrder.Pure K 1 (axial_change B 1 1) := by
  have h₁ := cancellation D₀ (difference (zz_reg hf) (one_reg _)) (zz_zero hf)
  have h₂ := ShapeOrder.Pure.high
    ((rated D₀ (xx_reg hf) false).mul ((r_shift hf D₀ false).power 2)) 1
  apply (h₁.add h₂).eq
  intro q p
  simp [axial_change,outer,normalRow,tangentRow,Strip.normal,Strip.tangent,val,slide]
  ring

lemma axial_change22 (B : AxialBlock v P) : ShapeOrder.Pure K 1 (axial_change B 2 2) := by
  apply (cancellation D₀ (difference (xx_reg hf) (square (rho_reg _))) (xx_zero hf)).eq
  intro q p
  simp [axial_change,outer,normalRow,tangentRow,Strip.normal,Strip.tangent,val,slide,rho]

lemma axial_change00 (hv : ShapeOrder.Pure K 1 (axial_potential B)) :
    ShapeOrder.Pure K 1 (axial_change B 0 0) := by
  have h₁ := ShapeOrder.Pure.high
    ((rated D₀ (zz_reg hf) false).mul ((r_normal hf D₀).power 2)) 1
  have h₂ := ShapeOrder.Pure.high
    ((rated D₀ (xx_reg hf) false).mul ((r_tangent hf D₀ false).power 2)) 1
  apply ((h₁.add h₂).add hv).eq
  intro q p
  simp [axial_change,outer,normalRow,tangentRow,Strip.normal,Strip.tangent,val]
  ring
end Corner.ShapeKinetic

-- Fibre-weighted version of Resonant.ShapeKinetic.Mixed
namespace Corner.ShapeKinetic
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapeAngle (base)

lemma axial_change02 (B : AxialBlock v P) (D₀ : ShapeSlide.Domain P.I K) :
    Rated K true 1 (axial_change B 0 2) := by
  apply ((rated D₀ (xx_reg B.family) true).mul (r_tangent B.family D₀ true)).neg.eq
  intro q p
  simp [axial_change,outer,normalRow,tangentRow,Strip.normal,Strip.tangent,val]

lemma axial_change12 (B : AxialBlock v P) (D₀ : ShapeSlide.Domain P.I K) :
    Rated K true 1 (axial_change B 1 2) := by
  apply ((rated D₀ (xx_reg B.family) true).mul (r_shift B.family D₀ true)).neg.eq
  intro q p
  simp [axial_change,outer,normalRow,tangentRow,Strip.normal,Strip.tangent,val]

lemma axial_paired (D₀ : ShapeSlide.Domain P.I K)
    (hk : K ⊆ interior B.K) (hs : S.L.potential = v.lower)
    (he : i = 2 ↔ j = 2)
    (ha : ShapeOrder.Pure K (GroundForm.parity i * GroundForm.parity j) (axial_change B i j)) :
    Strong K i j (ShapeSpeed.axial_matrix B S i j) :=
  (pure_slot B.family D₀.inside he ha).congr (axial_model hk hs i j)

lemma axial_separate (D₀ : ShapeSlide.Domain P.I K)
    (hk : K ⊆ interior B.K) (hs : S.L.potential = v.lower)
    (he : ¬ (i = 2 ↔ j = 2)) (ha : Rated K true 1 (axial_change B i j)) :
    Strong K i j (ShapeSpeed.axial_matrix B S i j) :=
  (mixed_slot B.family D₀.inside he ha).congr (axial_model hk hs i j)

lemma axial_swap (hh : Strong K i j (ShapeSpeed.axial_matrix B S i j)) :
    Strong K j i (ShapeSpeed.axial_matrix B S j i) := by
  rw [show ShapeSpeed.axial_matrix B S j i = ShapeSpeed.axial_matrix B S i j from
    funext fun _ => corrected_symm _ _ _ _ _]
  exact hh.swap

theorem axial_slots (D₀ : ShapeSlide.Domain P.I K)
    (hk : K ⊆ interior B.K) (hs : S.L.potential = v.lower)
    (hv : ShapeOrder.Pure K 1 (axial_potential B)) : AxialSlots B S K := by
  have h₀₀ := axial_paired (i := 0) (j := 0) D₀ hk hs (by decide) (by
    simpa [GroundForm.parity] using axial_change00 B.family D₀ hv)
  have h₀₁ := axial_paired (i := 0) (j := 1) D₀ hk hs (by decide) (by
    simpa [GroundForm.parity] using axial_change01 B.family D₀ B)
  have h₁₁ := axial_paired (i := 1) (j := 1) D₀ hk hs (by decide) (by
    simpa [GroundForm.parity] using axial_change11 B.family D₀ B)
  have h₂₂ := axial_paired (i := 2) (j := 2) D₀ hk hs (by decide) (by
    simpa [GroundForm.parity] using axial_change22 B.family D₀ B)
  have h₀₂ := axial_separate (i := 0) (j := 2) D₀ hk hs (by decide) (axial_change02 B D₀)
  have h₁₂ := axial_separate (i := 1) (j := 2) D₀ hk hs (by decide) (axial_change12 B D₀)
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₀₀
  · exact h₀₁
  · exact h₀₂
  · exact axial_swap h₀₁
  · exact h₁₁
  · exact h₁₂
  · exact axial_swap h₀₂
  · exact axial_swap h₁₂
  · exact h₂₂
end Corner.ShapeKinetic
