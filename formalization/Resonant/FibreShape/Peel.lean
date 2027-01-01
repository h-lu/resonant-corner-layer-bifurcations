module
public import Resonant.FibreShape.Potential
public import Resonant.ShapePeel.Potential
public import Resonant.ShapePeel.Rows
public import Resonant.ShapePeel.Entries
public import Resonant.ShapePeel.Head
public import Resonant.ShapePeel.Global
public import Resonant.SmallBand.Spacing
public import Resonant.SmallBand.Multiplicity

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ShapePeel.Potential
namespace Corner.ShapePeel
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
open ShapePotential (read)
variable {R T : ShapeOrder.Family} {A E : ℕ → Profile}

def axial_raw (B : AxialBlock v P) : ShapeOrder.Family := fun q p => pot (B.Y q.1) q.2 p

def axial_coef (B : AxialBlock v P) (n : ℕ) : Profile :=
  fun p z => 2 * ShapeCut.rad P (B.profile n) p z

lemma axial_coef_reg (B : AxialBlock v P) (n : ℕ) : Symbolic P.I (axial_coef B n) :=
  ⟨_,(ShapeCut.growth B.family (B.profiles.data n)).scale_by B.family.1 _⟩

lemma axial_raw_source (B : AxialBlock v P) : Source (interior B.K) (axial_raw B) (axial_coef B) := by
  have ha (n : ℕ) := (axial_coef_reg B n).restrict (interior_subset.trans B.inside)
  refine ⟨ha,fun K d n => ?_⟩
  apply descend ha d (m := 2*(n+1)+1) (by omega)
  refine ⟨0,2,two_pos,?_⟩
  filter_upwards [inside K,(time K).eventually
    (ShapeTail.axial_value B.choice B.profiles B.family B.inside n)] with y hy he
  have hz : |y.2.1| ≤ 8*Rlog y.1.2 :=
    le_trans hy.2 (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  specialize he _ (interior_subset (d.inside hy.1)) _ hz y.2.2
  rw [trunc_at,Finset.mul_sum] at he
  simp only [Pi.sub_apply,Pi.sub_apply,GroundForm.height,pow_zero,mul_one,sample,axial_coef,
    ShapeCut.rad,mul_left_comm _ (2:ℝ)]
  exact he

lemma axial_coef_center (B : AxialBlock v P) (hp : p ∈ Sector P.I) (z : ℝ) :
    (ShapeKinetic.width P p 0)^2 * axial_coef B 0 p z = 2 * v.lower z := by
  rw [ShapeKinetic.width_zero,axial_coef,mul_left_comm]
  exact congrArg (fun x : ℝ => 2*x) (ShapePotential.axial_center B (q := (p.1,0)) hp.1 (z,p.2))

lemma axial_coef_even (B : AxialBlock v P) (p : Plane) : Function.Even (axial_coef B 0 p) := by
  intro z
  exact congrArg (fun x : ℝ => 2*x) (ShapePotential.axial_even B (p.1,0) (z,p.2))

lemma axial_coef_odd (hp : p ∈ Sector (interior B.K)) : Function.Odd (axial_coef B 1 p) := by
  intro z
  change 2 * (B.Y p.1).first (-z) p.2 = -(2 * (B.Y p.1).first z p.2)
  rw [← mul_neg]
  exact congrArg (fun x : ℝ => 2*x) (ShapePotential.axial_odd_first (interior_subset hp.1) p.2 z)
end Corner.ShapePeel

-- Fibre-weighted version of Resonant.ShapePeel.Rows
namespace Corner.ShapePeel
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
open ShapePotential (read)
variable {R T : ShapeOrder.Family} {A E : ℕ → Profile}
open ShapeKinetic

def axial_potentialD (B : AxialBlock v P) : Profile := fun p z =>
  (width P p 0)^2 * axial_coef B 1 p z + z * deriv ((width P ^ 2) p) 0 * axial_coef B 0 p z

lemma axial_potential_start (B : AxialBlock v P) :
    Start (interior B.K) (ShapeKinetic.axial_potential B) 0 (axial_potentialD B) := by
  have hi := interior_subset.trans B.inside
  have ho : IsOpen (interior B.K) := isOpen_interior
  have hr : Start (interior B.K) (axial_raw B) (axial_coef B 0) (axial_coef B 1) :=
    ⟨_,axial_raw_source B,fun _ _ => rfl,fun _ _ => rfl⟩
  have hw := ShapeKinetic.square (width_reg B.family)
  have ha := (Start.moving hw B.family.1 hi).mul hr ho
  have hb : Symbolic (interior B.K) (fun _ z => 2 * v.lower z) := by
    obtain ⟨m,hm⟩ := (axial_raw_source B).reg 0
    have hh : Growing (interior B.K) 0 (fun p _ => (width P p 0)^2) := by
      have hg := Growing.fixed (hw.cut 0)
      exact ⟨hg.both.restrict (prod_mono hi (subset_univ _)),fun _ hr => hg.periodic _ (hi hr)⟩
    refine ⟨_,(hh.mul hm ho).congr ho fun p hp z => ?_⟩
    exact (axial_coef_center B ⟨hi hp.1,trivial⟩ z).symm
  apply (ha.sub (Start.fixed hb) ho).congr
  · intro p hp
    exact funext fun z => sub_eq_zero.mpr (axial_coef_center B ⟨hi hp.1,trivial⟩ z)
  rw [sub_zero]
  exact fun _ _ => rfl
end Corner.ShapePeel

-- Fibre-weighted version of Resonant.ShapePeel.Entries
namespace Corner.ShapePeel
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
open ShapePotential (read)
variable {R T : ShapeOrder.Family} {A E : ℕ → Profile}
open ShapeKinetic

def axial_first (B : AxialBlock v P) (i j : Axis) : Profile := fun p z =>
  vary 1 (z * deriv (zz P p) 0) Strip.normal (normalD P p z) i j +
  vary (p.1^2) (z * deriv (xx P p) 0) Strip.tangent (tangentD P p z) i j +
  outer (axial_potentialD B p z) val i j

lemma axial_scalar_start (B : AxialBlock v P) (i j : Axis) :
    Start (interior B.K) (fun q p => outer (ShapeKinetic.axial_potential B q p) val i j)
      0 (fun p z => outer (axial_potentialD B p z) val i j) := by
  have h := ((axial_potential_start B).mul (Start.constant _ (val i)) isOpen_interior).mul
    (Start.constant _ (val j)) isOpen_interior
  simp only [zero_mul,zero_add] at h
  exact h

lemma axial_change_start (B : AxialBlock v P) (i j : Axis) :
    Start (interior B.K) (axial_change B i j) 0 (axial_first B i j) := by
  have hi := interior_subset.trans B.inside
  have h := ((radial_start B.family hi isOpen_interior i j).add
    (angular_start B.family hi isOpen_interior i j) isOpen_interior).add
    (axial_scalar_start B i j) isOpen_interior
  rw [zero_add,zero_add] at h
  exact h

lemma axial_first_swap (B : AxialBlock v P) (i j : Axis) : axial_first B i j = axial_first B j i := by
  ext p z
  rw [axial_first,axial_first,vary_swap _ _ _ _ i j,vary_swap (p.1^2) _ _ _ i j]
  unfold outer
  ring
end Corner.ShapePeel

-- Fibre-weighted version of Resonant.ShapePeel.Head
namespace Corner.ShapePeel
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
open ShapePotential (read)
variable {R T : ShapeOrder.Family} {A E : ℕ → Profile}
open ShapeKinetic

lemma axial_potentialD_odd (hp : p ∈ Sector (interior B.K)) :
    Function.Odd (axial_potentialD B p) := by
  intro z
  rw [axial_potentialD,axial_potentialD,axial_coef_even B p,axial_coef_odd hp]
  ring

lemma axial_diag (hp : p ∈ Sector (interior B.K)) (i : Axis) : Function.Odd (axial_first B i i p) := by
  intro z
  fin_cases i <;>
    simp [axial_first,vary,Strip.normal,Strip.tangent,val,normalD,tangentD,outer]
  exact axial_potentialD_odd hp z

lemma axial_cross (B : AxialBlock v P) (p : Plane) : Function.Even (axial_first B 0 1 p) := by
  intro z
  simp [axial_first,vary,Strip.normal,Strip.tangent,val,normalD,tangentD,outer]

lemma axial_mixed (B : AxialBlock v P) (p : Plane) (z : ℝ) :
    axial_first B 1 2 p z = z * tilt P p.1 p.2 := by
  simp [axial_first,vary,Strip.normal,Strip.tangent,val,normalD,tangentD,outer,tilt]
  ring
variable {Z : ShapePencil.Entries}

structure AxialExpansion (B : AxialBlock v P) (Z : ShapePencil.Entries) : Prop
    extends ShapePencil.Head (interior B.K) Z (tilt P) where
  rem : ∀ ⦃K⦄, K ⊆ interior B.K → IsCompact K → ∀ i j n,
    Size K (n+1) (axial_change B i j - step * sample (Z i j) n)

theorem axial_expand (B : AxialBlock v P) : ∃ Z, AxialExpansion B Z := by
  choose A ha hz he using show ∀ i j, ∃ A, Source (interior B.K) (axial_change B i j) A ∧
      EqOn (A 0) 0 (Sector (interior B.K)) ∧
      EqOn (A 1) (axial_first B i j) (Sector (interior B.K)) from axial_change_start B
  let Z : ShapePencil.Entries := fun i j n => A i j (n+1)
  have hh (p) (hp : p ∈ Sector (interior B.K)) (i j : Axis) : Z i j 0 p = axial_first B i j p :=
    he i j hp
  have hi := interior_subset.trans B.inside
  refine ⟨Z,⟨⟨isOpen_interior,fun _ h => ShapeAngle.pos B.family (hi h),
    fun i j n => (ha i j).reg _⟩,?_,?_,?_,?_,tilt_reg B.family hi⟩,?_⟩
  · intro p hp i
    rw [hh p hp]
    exact axial_diag hp i
  · intro p hp
    rw [hh p hp]
    exact axial_cross B p
  · intro p hp i j
    rw [hh p hp,hh p hp,axial_first_swap]
  · intro p hp z
    rw [hh p hp,axial_mixed]
  intro K hk hc i j n
  have ht := (ha i j).rem ⟨isOpen_interior,hc,hk⟩ (n+1)
  rw [sample_tail] at ht
  apply ht.congr
  filter_upwards [inside K] with y hy
  have hu : read (A i j 0) y.1 y.2 = 0 :=
    congrFun (hz i j (show (y.1.1,y.2.2) ∈ Sector (interior B.K) from ⟨hk hy.1,trivial⟩)) _
  rw [Pi.sub_apply,Pi.sub_apply,Pi.add_apply,Pi.add_apply,hu,zero_add]
  rfl

theorem axial_series (B : AxialBlock v P) :
    ∃ Z A e, AxialExpansion B Z ∧ ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) A e := by
  obtain ⟨Z,hz⟩ := axial_expand B
  obtain ⟨A,e,h⟩ := hz.toHead.series B.cal
  exact ⟨Z,A,e,hz,h⟩
end Corner.ShapePeel

-- Fibre-weighted version of Resonant.ShapePeel.Global
namespace Corner.ShapePeel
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
open ShapePotential (read)
variable {R T : ShapeOrder.Family} {A E : ℕ → Profile}
open ShapeKinetic
variable {Z : ShapePencil.Entries}

def axial_discrepancy (B : AxialBlock v P) (S : Scale) (i j : Axis) (A : ℕ → Profile) (n : ℕ) :
    ShapeOrder.Family := fun q p =>
  Shear.normalized S (B.Y q.1) i j q.2 p - switch (B.Y q.1) q.2 p.1 * (q.2 * sample A n q p)

lemma AxialExpansion.local_bound (H : AxialExpansion B Z) (hk : K ⊆ interior B.K) (hc : IsCompact K)
    (hs : S.L.potential = v.lower) (i j : Axis) (n : ℕ) :
    Size K (n+1) (axial_discrepancy B S i j (Z i j) n) := by
  have ht := (gate_size K).mul (H.rem hk hc i j n)
  rw [zero_add] at ht
  apply ht.congr
  filter_upwards [inside K,pos K,ShapeKinetic.axial_valid hk] with y hy hh hv
  have he := Shear.restore hs (B.Y y.1.1) ⟨y.1.2,y.2,hy.2⟩ i j hh
  rw [ShapeKinetic.axial_change_eq B hy.2 hv.self_of_nhds] at he
  simp only [Pi.mul_apply,Pi.sub_apply,step,axial_discrepancy,he,mul_sub]
  rfl

theorem AxialExpansion.global_bound (H : AxialExpansion B Z) (hk : K ⊆ interior B.K) (hc : IsCompact K)
    (hs : S.L.potential = v.lower) (i j : Axis) (n : ℕ) :
    ∃ m : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ p,
      |axial_discrepancy B S i j (Z i j) n (ρ,h) p| ≤ C * h^(n+1) * (1+|p.1|)^m := by
  obtain ⟨m,C,hC,he⟩ := H.local_bound hk hc hs i j n
  refine ⟨m,C,hC,?_⟩
  filter_upwards [freq.mp he,B.regular] with h ht hh ρ hr p
  by_cases hp : InBand h p
  · exact ht _ hr p hp
  have hd := (hh _ (interior_subset (hk hr))).toValid
  rw [axial_discrepancy,Shear.outside hd S hp,hd.off (le_of_not_ge hp),zero_mul,sub_zero,abs_zero]
  have := hd.hp
  positivity
end Corner.ShapePeel

-- Fibre-weighted version of Resonant.SmallBand.Spacing
namespace Corner.SmallBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
open Rungs
variable {A E : ℝ} {w f g : graph S.A} {Q : Problem S} {R : Resolution Q} {N : ℕ}
open ShapeSpeed

lemma axial_window (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (hc : h^3 ≤ γ/8) (hh : h ≤ 1)
    (ht : |B.levels ρ h n m τ| ≤ h^3) :
    |(h*ρ*n)^2 - offset v h m| ≤ (coefficient S γ C + 1)*h^2 := by
  have he := (H.band (c := γ/8) (n := n) (m := m) le_rfl
    ⟨Or.inl rfl,Or.inr ⟨τ,ht.trans hc⟩⟩ τ).bound
  change |B.levels ρ h n m τ - (-v.a + (h*ρ*n)^2 + (h*m)^2)| ≤ _ at he
  rw [offset,abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp ht,mul_le_mul_of_nonneg_right hh (sq_nonneg h)]
end Corner.SmallBand

-- Fibre-weighted version of Resonant.SmallBand.Multiplicity
namespace Corner.SmallBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
open Rungs
variable {A E : ℝ} {w f g : graph S.A} {Q : Problem S} {R : Resolution Q} {N : ℕ}
open Passage

lemma axial_locate (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D) (R : Resolution Q)
    (ho : ∀ i, COrdered v (B.Y ρ) h m (i+1) (R.val i)) (i : ℕ) :
    ∃ n τ, ix n τ = i ∧ B.levels ρ h n m τ = R.val i := by
  obtain ⟨n,τ,hn⟩ := Azimuth.occurrence i
  exact ⟨n,τ,by rw [ix,hn,Nat.add_sub_cancel],Azimuth.unique (H.ordered n m τ) (hn.symm ▸ ho i)⟩

lemma axial_detune (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (hc : h^3 ≤ γ/8) (hh : h ≤ 1) (hd : ρ⁻¹ ≤ A)
    (R : Resolution Q) (ho : ∀ i, COrdered v (B.Y ρ) h m (i+1) (R.val i))
    (hk : 2 < (R.val ⁻¹' Passage.box h).ncard) :
    |offset v h m| ≤ threshold (coefficient S γ C + 1) A * h^2 := by
  by_contra! he
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (ne_of_gt (lt_trans (by decide) hk))
  obtain ⟨n,σ,_,hn⟩ := axial_locate H R ho i
  have h₁ := axial_window H hc hh (show |B.levels ρ h n m σ| ≤ h^3 by rw [hn]; exact box_mem.mp hi)
  apply hk.not_ge
  refine (Set.ncard_le_ncard (t := {ix n false,ix n true}) ?_ ((finite_singleton _).insert _)).trans
    ((Set.ncard_insert_le ..).trans (by simp))
  intro j hj
  obtain ⟨k,τ,hk',hf⟩ := axial_locate H R ho j
  have h₂ := axial_window H hc hh (show |B.levels ρ h k m τ| ≤ h^3 by rw [hf]; exact box_mem.mp hj)
  have hu := unique_label H.valid.hp (show 0 < ρ from H.valid.rho) hd he h₂ h₁
  rw [← hk',hu]
  cases τ <;> simp

theorem axial_alternative (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (hc : h^3 ≤ γ/8) (hh : h ≤ 1) (hd : ρ⁻¹ ≤ A) (m : ℕ) :
    (∃ p ≤ 2, CCount v (B.Y ρ) h m (Passage.box h) p) ∨
    (|offset v h m| ≤ threshold (coefficient S γ C + 1) A * h^2 ∧
      Triple S (B.Y ρ) h m) := by
  let U := H.valid.bound S
  let F := U.data H.ground.potential m
  obtain ⟨R⟩ := resolve F.prob
  choose e he hu using F.entry R (Orbit.regular U m)
  have ho := orth_fields R.basis hu
  rcases le_or_gt (R.val ⁻¹' Passage.box h).ncard 2 with ht|ht
  · exact Or.inl ⟨_,ht,F.count R bddAbove_Icc he ho⟩
  exact Or.inr ⟨axial_detune H hc hh hd R (F.ordered R he ho) ht,triple R rfl ht⟩

lemma axial_uniform_inverse (B : AxialBlock v P) : ∃ A > 0, ∀ ρ ∈ B.K, ρ⁻¹ ≤ A := by
  obtain ⟨A,hA,hb⟩ := ShapeSpeed.axial_compact_factor B
  refine ⟨A,hA,fun ρ hr => le_trans ?_ (hb ρ hr)⟩
  exact (inv_anti₀ (lt_min zero_lt_one (B.smooth (B.inside hr)).1) (min_le_right 1 ρ))
end Corner.SmallBand
