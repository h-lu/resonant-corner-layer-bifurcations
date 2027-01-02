module
public import Resonant.DirectTransfer.Adjust

@[expose] public noncomputable section
namespace Corner.DirectTransfer
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}
open Crossing Up
open StaticFrames Coverage
variable {D : Set (E N)} {P₀ : Feet N r₀} {α θ : ι → ℝ} {e₀ : ι → Fin k → Packet r₀} {b₀ : ι → Fin k → Field N} {S : ℝ}
open BandTransfer ReverseTransfer LogBounds
variable {l₀ : ι → Fin k → ℝ} {f₀ : ι → Fin k → Field N}
    {v₀ p₀ : ι → Fin k → X B} {ℓ : ι → ℝ}
    {F₀ : ι → Frame B m} {M₀ : ι → MatrixR m} {Ξ₀ : ι → Fin k → E m}

def scale (N : ℕ) (h : ℝ) := Real.sqrt (density N h)

lemma scale_pos (N : ℕ) (hh : 0 < h) : 0 < scale N h := Real.sqrt_pos.mpr (density_pos N hh)

lemma scale_square (N : ℕ) (hh : 0 < h) : scale N h ^ 2 = density N h :=
  Real.sq_sqrt (density_pos N hh).le

lemma scaled (β : Weight B) (hh : 0 < h)
    (hf : Reduce.Realizes B f ((scale N h)⁻¹ • u))
    (hg : Reduce.Realizes B g ((scale N h)⁻¹ • v)) :
    weighted B.d β.field (density N) h f g = β.mass u v := by
  have hs := (scale_pos N hh).ne'
  rw [weighted_real β _ _ hf hg,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
    ← scale_square N hh]
  field_simp

lemma orthogonal (hf : WFrame B.d U β.field (density N) h I e) (hh : 0 < h) :
    ∃ Z : Frame B k, Ortho β Z ∧ ∀ j, Reduce.Realizes B (e j) (put Z (scale N h) (Cluster.axis j)) := by
  let s := scale N h
  let y (j : Fin k) := res B (classical_cont (hf.2.1 j))
  let Z : Frame B k := ∑ j, (EuclideanSpace.proj j : E k →L[ℝ] ℝ).smulRight (s • y j)
  have hr (j : Fin k) : Reduce.Realizes B (e j) (put Z s (Cluster.axis j)) := by
    have hz : Z (Cluster.axis j) = s • y j := by
      simp [Z,sum_apply,Cluster.axis]
    rw [put_apply,hz,inv_smul_smul₀ (scale_pos N hh).ne']
    exact fun _ => rfl
  refine ⟨Z,fun x => ?_,hr⟩
  ext j
  have hn (q : Fin k) :
      β.mass (Z (Cluster.axis j)) (Z (Cluster.axis q)) = if j = q then 1 else 0 :=
    (scaled β hh (hr j) (hr q)).symm.trans (hf.2.2.1 j q)
  rw [get_apply,cols Z x,map_sum]
  simp [hn]

lemma Slice.contains (H : Slice β U h I S ε T M)
    (hf : WFrame B.d U β.field (density N) h I e) (ho : Ortho β Z)
    (hr : ∀ j, Reduce.Realizes B (e j) (put Z (scale N h) (Cluster.axis j))) (x : E k) :
    T (get β k T (Z x)) = Z x := by
  let s := scale N h
  have hs := (scale_pos N H.at_h.pos).ne'
  obtain ⟨l,p,hp,hq⟩ := hf.1.1
  let y := fun j => coeffs B.d β.field (density N) h e (p j)
  have hy (j : Fin k) : Reduce.Realizes B (p j) (s⁻¹ • Z (y j)) :=
    fun z => (hf.2.2.2 _ (hp j).1 _ (hp j).2 z.2).symm.trans (synth_rep hr (y j) z)
  have he : Orthonormal ℝ y := by
    apply orthonormal_iff_ite.mpr
    intro j q
    rw [← ho.inner,← scaled β H.at_h.pos (hy j) (hy q)]
    split
    · subst q; exact (hp j).2.2.1
    · exact hq _ _ ‹_›
  have ht (j : Fin k) : T (get β k T (Z (y j))) = Z (y j) := by
    have h₁ := H.spans _ (hp j).1 _ (hp j).2 _ (hy j)
    rw [map_smul,map_smul] at h₁
    exact smul_right_injective _ (inv_ne_zero hs) h₁
  rw [← AlmostFrame.reconstruct he x]
  simp only [map_sum,map_smul,ht]

structure Coordinates (β : Weight B) (U : Family N) (h : ℝ) (e : Fin k → Field N)
    (T : Frame B k) (M : MatrixR k) (x : Fin k → E k) : Prop where
  ortho : Orthonormal ℝ x
  rep : ∀ j, Reduce.Realizes B (e j) (put T (scale N h) (x j))
  matrix : ∀ j q, FieldEnergy.entry B.d U β.field (density N) h e j q = ⟪x j,M (x q)⟫

lemma Slice.coordinates (H : Slice β U h I S ε T M)
    (hf : WFrame B.d U β.field (density N) h I e) :
    ∃ x, Coordinates β U h e T M x := by
  obtain ⟨Z,ho,hr⟩ := orthogonal hf H.at_h.pos
  let x := fun j => get β k T (Z (Cluster.axis j))
  have hx (j : Fin k) : T (x j) = Z (Cluster.axis j) := H.contains hf ho hr _
  have hy (j : Fin k) : Reduce.Realizes B (e j) (put T (scale N h) (x j)) := by
    rw [put_apply,hx]
    exact hr j
  refine ⟨x,orthonormal_iff_ite.mpr fun j q => ?_,hy,fun j q => ?_⟩
  · rw [← H.ortho.inner,hx,hx,ho.inner,inner_axis]
    simp [Cluster.axis]
  · have ht := weight_real β (action_real H.at_h.pos H.at_h.field (ref_real H.at_h)
      (hf.2.1 q) (hy q) (H.inv.put _ _))
    rw [β.cancel] at ht
    exact (scaled β H.at_h.pos (hy j) ht).trans (H.ortho.inner _ _)

end Corner.DirectTransfer
