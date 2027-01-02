module
public import Resonant.FibreShape.Smooth
public import Resonant.ShapeTail.Series
public import Resonant.ShapeTail.Majorant
public import Resonant.ShapeTail.Value
public import Resonant.ShapeWindow.Shift
public import Resonant.ShapeWindow.Order
public import Resonant.ShapeWindow.Polynomial
public import Resonant.ShapeWindow.Control

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ShapeTail.Series
namespace Corner.ShapeTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}
open ShapeCut ShapeSum
variable {k J : ℕ} {q : ShapeCut.Box}

lemma axial_term_smooth (h₀ : Chosen P K S θ α) (hs : AxialProfiles v P S)
    (hf : TorusFamily P) (hr : ρ ∈ P.I) (h z x : ℝ) (j : ℕ) :
    ContDiffAt ℝ ∞ (term P S θ α ρ h j) (0,0,z,x) := by
  have hh := ShapeSum.axial_smooth_term h₀ hs hf hr j z x h
  rw [← origin_eq] at hh
  exact hh.comp _ (box_smooth ρ h).contDiffAt
end Corner.ShapeTail

-- Fibre-weighted version of Resonant.ShapeTail.Majorant
namespace Corner.ShapeTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}
open ShapeCut ShapeSum
variable {k J : ℕ} {q : ShapeCut.Box}

theorem axial_estimate (h₀ : Selection P K S θ α) (hs : AxialProfiles v P S)
    (hf : TorusFamily P) (hk : K ⊆ P.I) (hr : ρ ∈ K) (hh : h ∈ Ioc (0:ℝ) 1)
    (hz : |z| ≤ 8*Rlog h) (x : ℝ) (n : ℕ) :
    ContDiffAt ℝ ∞ (tail P S θ α ρ h n) (0,0,z,x) ∧
    ∀ k ≤ n+1, ‖iteratedFDeriv ℝ k (tail P S θ α ρ h n) (0,0,z,x)‖ ≤ h^(half n) := by
  obtain ⟨m,he⟩ := finite_tail h₀.toChosen hh.1 ρ z x n
  have ht := axial_term_smooth h₀.toChosen hs hf (hk hr) h z x
  refine ⟨(ContDiffAt.sum fun i _ => ht (n+i)).congr_of_eventuallyEq he,fun k hkn => ?_⟩
  have heq : (fun q => ∑ i ∈ Finset.range m, term P S θ α ρ h (n+i) q) =
      ∑ i ∈ Finset.range m, term P S θ α ρ h (n+i) := by
    ext q
    rw [Finset.sum_apply]
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds,heq,iteratedFDeriv_sum_apply
    (fun i _ => (ht (n+i)).of_le (by simp))]
  apply le_trans (norm_sum_le ..)
  have hp := hh.1
  calc
    _ ≤ ∑ i ∈ Finset.range m, (1/2:ℝ)^(i+1)*h^(half n) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (h₀.wide (n+i) ρ hr h hh.1 z hz x k (by omega)).trans (decrease hh n i)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) (geometric m)
end Corner.ShapeTail

-- Fibre-weighted version of Resonant.ShapeTail.Value
namespace Corner.ShapeTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}
open ShapeCut ShapeSum
variable {k J : ℕ} {q : ShapeCut.Box}

lemma axial_value (h₀ : Selection P K S θ α) (hs : AxialProfiles v P S)
    (hf : TorusFamily P) (hk : K ⊆ P.I) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ z, |z| ≤ 8*Rlog h → ∀ x,
    |raw P S θ α ρ h z x - 2 * ShapeTaylor.trunc (2*(n+1)+1) S (ρ,x)
      (radius P ρ x*z) h| ≤ 2 * h^n := by
  filter_upwards [(cut_one h₀.toChosen (2*(n+1))).filter_mono nhdsWithin_le_nhds,
    Ioc_mem_nhdsGT one_pos] with h he hh ρ hr z hz x
  have ht := (axial_estimate h₀ hs hf hk hr hh hz x (2*(n+1))).2 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,tail,origin_eq] at ht
  have hu : h^(half (2*(n+1))) ≤ h^n := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
    simp only [half,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    linarith
  rw [ShapeSum.raw,← finite_eq he,← mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_pos two_pos]
  exact mul_le_mul_of_nonneg_left (ht.trans hu) two_pos.le
end Corner.ShapeTail

-- Fibre-weighted version of Resonant.ShapeWindow.Shift
namespace Corner.ShapeWindow
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {Λ : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}
open ShapePlace
open JetPull (Slot)
open ShapeTail ShapeSum Away Mixed JetPull
variable {n m : ℕ}
variable {ι : Type} {R : Regime ι} {p : ι → Space} {u : ι → Slot}

lemma axial_shifted (h₀ : Selection P K S θ α) (hs : AxialProfiles v P S)
    (hf : TorusFamily P) (hk : K ⊆ P.I) (hr : ρ ∈ K) (hh : timeH h t ∈ Ioc (0:ℝ) 1)
    (hz : |z| ≤ 8*Rlog (timeH h t)) (x : ℝ) (n : ℕ) :
    ContDiffAt ℝ ∞ (tail P S θ α ρ h n) (0,t,z,x) ∧
    ∀ k ≤ n+1, ‖iteratedFDeriv ℝ k (tail P S θ α ρ h n) (0,t,z,x)‖ ≤ 1 := by
  obtain ⟨hg,hb⟩ := axial_estimate h₀ hs hf hk hr hh hz x n
  rw [← shift_eq] at hg hb
  constructor
  · have ht : ((0,0,z,x):ShapeCut.Box) = (0,t,z,x) - (0,t,0,0) := by ext <;> simp
    rw [ht] at hg
    have he := hg.comp (f := fun q : ShapeCut.Box => q - (0,t,0,0)) (0,t,z,x)
      (contDiffAt_id.sub contDiffAt_const)
    simpa [Function.comp_def] using he
  intro k hkn
  have he := hb k hkn
  rw [iteratedFDeriv_comp_add_right] at he
  simp only [Prod.mk_add_mk,zero_add,add_zero] at he
  exact he.trans (Real.rpow_le_one hh.1.le hh.2 (by unfold ShapeCut.half; positivity))
end Corner.ShapeWindow

-- Fibre-weighted version of Resonant.ShapeWindow.Order
namespace Corner.ShapeWindow
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {Λ : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}
open ShapePlace
open JetPull (Slot)
open ShapeTail ShapeSum Away Mixed JetPull
variable {n m : ℕ}
variable {ι : Type} {R : Regime ι} {p : ι → Space} {u : ι → Slot}

lemma axial_high (h₀ : Selection P K S θ α) (hs : AxialProfiles v P S)
    (hf : TorusFamily P) (hk : K ⊆ P.I) (hr : ρ ∈ K) (H : Window R p) (n : ℕ) :
    Path R p false n (fun i q => tail P S θ α ρ (R.h i) n (0,q.1,q.2.1,q.2.2.1)) := by
  have he := ((H.down.eventually (Ioc_mem_nhdsGT one_pos)).and (wide H)).mono
    fun i hi => axial_shifted h₀ hs hf hk hr hi.1 hi.2 (p i).2.2.1 n
  apply Run.pre embed (f := fun i => tail P S θ α ρ (R.h i) n)
  exact Run.of_iterated (he.mono fun _ hi => hi.1) fun k hk =>
    Cost.of_le (Rate.const R (a := 1) zero_le_one) (he.mono fun _ hi =>
      hi.2 k (hk.trans (Nat.le_succ n)))
end Corner.ShapeWindow

-- Fibre-weighted version of Resonant.ShapeWindow.Polynomial
namespace Corner.ShapeWindow
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {Λ : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}
open ShapePlace
open JetPull (Slot)
open ShapeTail ShapeSum Away Mixed JetPull
variable {n m : ℕ}
variable {ι : Type} {R : Regime ι} {p : ι → Space} {u : ι → Slot}

lemma axial_coefficient (hs : AxialProfiles v P S) (hf : TorusFamily P)
    (hr : ρ ∈ P.I) (H : Window R p) (n j : ℕ) :
    Path R p false n (fun _ q => ShapeCut.rad P (S j) (ρ,q.2.2.1) q.2.1) := by
  have hg : ShapeODE.Growing P.I (j+1:ℕ) (ShapeCut.rad P (S j)) :=
    (ShapeCut.growth hf (hs.data j)).mono (by omega)
  let L : Space →L[ℝ] ShapeODE.Point := (0 : Space →L[ℝ] ℝ).prod position
  have eqv : (fun (_ : ι) (q : Space) => ShapeCut.rad P (S j) (ρ,q.2.2.1) q.2.1) =
      fun _ => shift ρ (ShapeCut.rad P (S j)) ∘ L := by
    funext i q
    change _ = ShapeODE.joint _ (((0,q.2.1,q.2.2.1):ShapeODE.Point)+(ρ,0,0))
    simp only [Prod.mk_add_mk,zero_add,add_zero]
    rfl
  rw [eqv]
  apply Run.pre L (f := fun _ => shift ρ (ShapeCut.rad P (S j)))
  have he (i) : L (p i) + (ρ,0,0) = (ρ,(p i).2.1,(p i).2.2.1) := by
    change ((0,(p i).2.1,(p i).2.2.1):ShapeODE.Point) + _ = _
    simp
  apply Run.of_iterated
  · apply Eventually.of_forall
    intro i
    have hh : ContDiffAt ℝ ∞ (ShapeODE.joint (ShapeCut.rad P (S j)))
        (L (p i) + (ρ,0,0)) := by
      rw [he]
      exact hg.reorder hr _ _
    exact hh.comp (f := fun q => q + (ρ,0,0)) (L (p i)) (contDiffAt_id.add contDiffAt_const)
  intro k _
  obtain ⟨C,hC,hb⟩ := hg.estimate hf.1 (singleton_subset_iff.mpr hr) isCompact_singleton k
  apply Cost.of_le (polynomial H (j+1) hC)
  filter_upwards with i
  unfold shift
  rw [iteratedFDeriv_comp_add_right,he]
  exact hb _ (mem_singleton ρ) _ _

lemma axial_initial (hs : AxialProfiles v P S) (hf : TorusFamily P)
    (hr : ρ ∈ P.I) (H : Window R p) (n m : ℕ) :
    Path R p false n (fun i q => ∑ j ∈ Finset.range m,
      (timeH (R.h i) q.1)^(j+1) * ShapeCut.rad P (S (j+1)) (ρ,q.2.2.1) q.2.1) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact Run.const R p n 0
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (((H.clock n).pow (m+1)).mul (axial_coefficient hs hf hr H n (m+1)))
end Corner.ShapeWindow

-- Fibre-weighted version of Resonant.ShapeWindow.Control
namespace Corner.ShapeWindow
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {Λ : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}
open ShapePlace
open JetPull (Slot)
open ShapeTail ShapeSum Away Mixed JetPull
variable {n m : ℕ}
variable {ι : Type} {R : Regime ι} {p : ι → Space} {u : ι → Slot}

lemma axial_low (h₀ : ShapeCut.Chosen P K S θ α) (hs : AxialProfiles v P S)
    (hf : TorusFamily P) (hr : ρ ∈ P.I) (H : Window R p) (n : ℕ) :
    Path R p false n (fun i q => ShapeTail.finite P S θ α ρ (R.h i) n
      (0,q.1,q.2.1,q.2.2.1)) := by
  apply (axial_initial hs hf hr H n n).congr
  filter_upwards [(H.down.mono_right nhdsWithin_le_nhds).eventually
    (eventually_eventually_nhds.mpr (cut_one h₀ n))] with i hi
  have hc : ContinuousAt (fun q : Space => timeH (R.h i) q.1) (p i) := by
    unfold timeH
    fun_prop
  filter_upwards [hc.eventually hi] with q hq
  apply Finset.sum_congr rfl
  intro j hj
  have he : θ (R.h i * Real.exp q.1 / α j) = 1 := hq j hj
  simp only [term,ShapeCut.sumTerm,scaledTerm,Real.exp_zero,mul_one,he,one_mul]
  rfl

lemma axial_path (h₀ : Selection P K S θ α) (hs : AxialProfiles v P S)
    (hf : TorusFamily P) (hk : K ⊆ P.I) (hr : ρ ∈ K) (H : Window R p) (n : ℕ) :
    Path R p false n (signal P ρ S θ α R) := by
  have hi := axial_high h₀ hs hf hk hr H n
  have hl := axial_low h₀.toChosen hs hf (hk hr) H n
  have he := axial_coefficient hs hf (hk hr) H n 0
  apply ((Run.const R p n (2:ℝ)).mul (he.add (hi.add hl))).congr
  refine Eventually.of_forall fun i => Eventually.of_forall fun q => ?_
  simp only [signal,raw,tail,logBox,Real.exp_zero,mul_one,sub_add_cancel]
  rfl

lemma axial_controlled (h₀ : Selection P K S θ α) (hs : AxialProfiles v P S)
    (hf : TorusFamily P) (hk : K ⊆ P.I) (hr : ρ ∈ K) (ht : Tube R u) :
    Controlled R (fun i => ((0:ℝ),u i)) (signal P ρ S θ α R) :=
  fun _ hp n => axial_path h₀ hs hf hk hr (ht.near hp) n
end Corner.ShapeWindow
