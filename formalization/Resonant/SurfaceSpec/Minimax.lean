module
public import Resonant.SurfaceSpec.Basis
public import TauCeti.Analysis.InnerProductSpace.Variational.MinMax

@[expose] public noncomputable section
namespace Corner.SurfaceSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}

namespace Expansion
variable {s : DataSet B a V ρ} (A : Expansion s) {S : Set ℝ}

lemma shifted (r : ℝ) (j) (v) : s.shifted r (A.vec j) v = (A.val j + r) * ⟪s.K (A.vec j),s.K v⟫ :=
  (s.eigen_iff r).mp (A.eig j) v

lemma minmax (k : ℕ) :
    IsLeast {L : ℝ | ∃ W : Submodule ℝ (B.space), k+1 ≤ Module.finrank ℝ W ∧
      ∀ v ∈ W, s.Q v v ≤ L * ‖s.K v‖^2} (A.val k) := by
  obtain ⟨r,ha⟩ := s.coercive
  have hn (v) : 0 ≤ s.shifted r v v := by
    obtain ⟨C,hC,h⟩ := ha
    exact le_trans (by positivity) (h v)
  have hm : Monotone (fun i => A.val i + r) := fun _ _ hij => add_le_add (A.mono hij) le_rfl
  have he := TauCeti.isLeast_minMax_of_hilbertBasis (B := (s.shifted r).toLinearMap₁₂)
    (J := s.K.toLinearMap) (s.symm_plus _) hn A.basis hm A.image (A.shifted r) k
  have hr (W : Submodule ℝ (B.space)) :
      Module.finrank ℝ W = Module.finrank ℝ (W.map s.K.toLinearMap) :=
    (Submodule.equivMapOfInjective s.K.toLinearMap s.inj W).finrank_eq
  have hiff (L : ℝ) (v : B.space) :
      (s.shifted r).toLinearMap₁₂ v v ≤ (L+r)*‖s.K.toLinearMap v‖^2 ↔
        s.Q v v ≤ L * ‖s.K v‖^2 := by
    change s.shifted r v v ≤ (L+r)*‖s.K v‖^2 ↔ _
    rw [s.plus,real_inner_self_eq_norm_sq,add_mul,add_le_add_iff_right]
  constructor
  · obtain ⟨W,hW,h⟩ := he.1
    exact ⟨W,hW.trans_eq (hr W).symm,fun v hv => (hiff _ _).mp (h v hv)⟩
  · rintro L ⟨W,hW,h⟩
    have hh : A.val k + r ≤ L + r :=
      he.2 (show ∃ W : Submodule ℝ (B.space), k+1 ≤ Module.finrank ℝ (W.map s.K.toLinearMap) ∧
        ∀ v ∈ W, (s.shifted r).toLinearMap₁₂ v v ≤ (L+r)*‖s.K.toLinearMap v‖^2 from
        ⟨W,hW.trans_eq (hr W),fun v hv => (hiff _ _).mpr (h v hv)⟩)
    exact le_of_add_le_add_right hh


lemma finite_span (hS : BddAbove S) (hv : s.Eigen l ξ) (hl : l ∈ S) :
    s.K ξ ∈ Submodule.span ℝ (range fun i : A.val ⁻¹' S => A.basis i) := by
  let F := (A.finite hS).toFinset
  have hz (i : ℕ) (hi : i ∉ F) : A.basis.repr (s.K ξ) i • A.basis i = 0 := by
    have hne : A.val i ≠ l := fun he => hi ((A.finite hS).mem_toFinset.mpr
      (show A.val i ∈ S from he ▸ hl))
    rw [HilbertBasis.repr_apply_apply,← A.image,(A.eig i).orthogonal hv hne,zero_smul]
  have he := (A.basis.hasSum_repr (s.K ξ)).unique (hasSum_sum_of_ne_finset_zero hz)
  rw [he]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨i,(A.finite hS).mem_toFinset.mp hi⟩,rfl⟩


end Expansion

end Corner.SurfaceSpec
