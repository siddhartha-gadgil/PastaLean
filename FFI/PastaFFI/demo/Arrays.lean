import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

/-
numpy demo for the FFI: arrays stay inside, only plain Python values cross the boundary.
-/
def dot_product := fun (xs : List Rat) ↦ fun (ys : List Rat) ↦ (show Rat from Libraries.numpy.pyNumpyDot xs ys)

attribute [simp, taste_ingr] dot_product

def dot_product'rn := fun (xs : List Float) ↦ fun (ys : List Float) ↦
  (show Float from Libraries.numpy.pyNumpyDot xs ys)

def elementwise_mean := fun (a : List (List Rat)) ↦ fun (w : List (List Rat)) ↦
  (show Rat from Libraries.numpy.pyNumpyMean (Libraries.numpy.pyNumpyMultiply a w))

attribute [simp, taste_ingr] elementwise_mean

def elementwise_mean'rn := fun (a : List (List Float)) ↦ fun (w : List (List Float)) ↦
  (show Float from Libraries.numpy.pyNumpyMean (Libraries.numpy.pyNumpyMultiply a w))

def gram_corner := fun (a : List (List Rat)) ↦
  (show Rat from
    let gram := Libraries.numpy.pyNumpyMatmul a (Libraries.numpy.pyNumpyTranspose a)
    gram⦋(0 : Int)⦌⦋(0 : Int)⦌)

attribute [simp, taste_ingr] gram_corner

def gram_corner'rn := fun (a : List (List Float)) ↦
  (show Float from
    let gram := Libraries.numpy.pyNumpyMatmul a (Libraries.numpy.pyNumpyTranspose a)
    gram⦋(0 : Int)⦌⦋(0 : Int)⦌)

def identity_trace := fun (n : Int) ↦ (show Rat from Libraries.numpy.pyNumpyTrace (Libraries.numpy.pyNumpyEyeRat n))

attribute [simp, taste_ingr] identity_trace

def identity_trace'rn := fun (n : Int) ↦
  (show Float from Libraries.numpy.pyNumpyTrace (Libraries.numpy.pyNumpyEyeFloat n))

def peak_index := fun (xs : List Rat) ↦ Libraries.numpy.pyNumpyArgmax xs

attribute [simp, taste_ingr] peak_index

def peak_index'rn := fun (xs : List Float) ↦ Libraries.numpy.pyNumpyArgmax xs

def first_column := fun (a : List (List Rat)) ↦
  (show List Rat from PastaLean.pyList (Libraries.numpy.pyNumpyTranspose a)⦋(0 : Int)⦌)

attribute [simp, taste_ingr] first_column

def first_column'rn := fun (a : List (List Float)) ↦
  (show List Float from PastaLean.pyList (Libraries.numpy.pyNumpyTranspose a)⦋(0 : Int)⦌)

end PastaLean.User.Root

